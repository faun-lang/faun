//! Emit just the helpers reached by the program. A helper uses the ordinary
//! instruction encoder and adds its own calls to the same list of fixups.
use super::{AUX, BELOW, BELOW_EQUAL, Code, EQUAL, Exact, HEAP, LESS, LOCALS, Loc, Mask, REGS, RESULT, RETURN_ADDRESS, SECOND};
use crate::runtime::{Callee,HEAP_SLOT,Op,Routine,Step};
use faun_tiny::ssa::{Host,wide};

fn home(n:u8,constants:&[i64])->Loc{
    match n{
        0=>Loc::None,
        HEAP_SLOT=>Loc::Reg(HEAP),
        _ if n>HEAP_SLOT=>{
            let id=n-HEAP_SLOT-1;
            i32::try_from(constants[usize::from(id)]).map_or_else(|_|Loc::Wide(id.into()),Loc::Num)
        }
        _=>{
            let i=usize::from(n-1);
            LOCALS.get(i).map_or_else(||Loc::Slot(-8*i32::try_from(i+1-LOCALS.len()).unwrap()),|&r|Loc::Reg(r))
        }
    }
}

impl Code {
    pub(super) fn complete(&mut self,routines:&[Routine]){
        let mut entries=[0;256];
        if !self.constants.is_empty(){
            self.primitive(Host::Freeze.into(),routines,&mut entries);
        }
        let mut i=0;
        loop {
            while i<self.calls.len(){
                let at=wide(self.calls[i]);
                self.primitive(self.pending(at),routines,&mut entries);
                i+=1;
            }
            let start=Callee::from(Exact::Start);
            if !self.needs_heap || entries[start.routine().unwrap()]!=0{break;}
            self.primitive(start,routines,&mut entries);
        }
        self.start_program();
        if self.needs_heap{self.enter_heap();}
        for at in std::mem::take(&mut self.calls) {
            let at=wide(at);
            let target=self.pending(at);
            let start=target.routine().map_or_else(||wide(self.functions[target.0].0),|id|entries[id]);
            assert_ne!(start,0);
            self.patch(at,start);
        }
    }

    fn primitive(&mut self,callee:Callee,routines:&[Routine],entries:&mut [usize]){
        let Some(id)=callee.routine() else{return;};
        if entries[id]!=0{return;}
        match id{
            0=>self.syscall(),
            1=>self.fail_exit(),
            _=>self.routine(&routines[id-2]),
        }
        entries[id]=self.position();
    }

    fn routine(&mut self,f:&Routine){
        self.homes.wide.clear();
        self.homes.wide.extend(f.constants);
        let locals=usize::from(f.slots).min(LOCALS.len());
        let spills=8*(i32::from(f.slots)-i32::try_from(locals).unwrap());
        self.homes.frame=spills+f.stack;
        self.frame=self.homes.frame!=0;
        let mut saved:Mask=LOCALS[..locals].iter().fold(0,|mask,r|mask | 1<<r);
        if !self.frame && f.code.iter().any(|s|s.0==Op::Call){saved|=RETURN_ADDRESS;}
        self.labels.resize(f.code.len(),0);
        let mut patches=Vec::new();
        for (i,&Step(op,d,x,y,n)) in f.code.iter().enumerate().rev(){
            self.needs_heap|=x==HEAP_SLOT || y==HEAP_SLOT;
            let [to,a,b]=[d,x,y].map(|v|home(v,f.constants));
            let arg=||Loc::Reg(REGS[usize::try_from(n).unwrap()]);
            match op{
                Op::Return=>{
                    self.ret();
                    self.restore(saved);
                    self.drop_frame();
                    self.copy(Loc::Reg(RESULT),a);
                    if b!=Loc::None{self.copy(Loc::Reg(SECOND),b);}
                }
                Op::Input=>self.copy(to,arg()),
                Op::Arg=>self.copy(arg(),a),
                Op::Move=>self.copy(to,a),
                Op::Call=>{
                    self.copy(to,Loc::Reg(RESULT));
                    self.call(Callee::helper(usize::try_from(n).unwrap()));
                }
                Op::Second=>self.copy(to,Loc::Reg(SECOND)),
                Op::Zero|Op::Jump=>{
                    let cc=(op==Op::Zero).then_some(EQUAL);
                    let dest=usize::try_from(n).unwrap();
                    if dest<=i {patches.push((self.back(cc),dest));}
                    else if self.position()!=self.labels[dest]{self.jump(cc,self.labels[dest]);}
                    if cc.is_some(){self.compare_words(a,Loc::Num(0));}
                }
                Op::Store=>{
                    self.write_memory(Self::source(a,RESULT),Self::source(b,AUX),n);
                    self.bring(b,AUX);
                    self.bring(a,RESULT);
                }
                _=>{
                    let out=Self::source(to,RESULT);
                    self.copy(to,Loc::Reg(out));
                    match op {
                        Op::Load=>{
                            self.read_memory(out,Self::source(a,RESULT),n);
                            self.bring(a,RESULT);
                        }
                        Op::Stack=>self.stack_address(out,spills+n),
                        Op::Eq|Op::Ne|Op::Lt|Op::Ge|Op::Le|Op::Gt|Op::Signed=>{
                            let cc=match op{
                                Op::Eq=>EQUAL, Op::Ne=>EQUAL^1,Op::Lt=>BELOW,Op::Ge=>BELOW^1,Op::Le=>BELOW_EQUAL,Op::Gt=>BELOW_EQUAL^1,_=>LESS,
                            };
                            self.set(cc,out);
                            self.compare_words(a,b);
                        }
                        _=>self.compute(op,out,a,b),
                    }
                }
            }
            self.labels[i]=self.position();
        }
        for (at,dest) in patches{self.patch(at,self.labels[dest]);}
        if self.frame{self.prologue();}
        self.save(saved);
    }
}
