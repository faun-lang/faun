#![allow(dead_code)]
mod bounds; pub use bounds::Bounds;
mod packs { pub const PACK: usize = 96; }
mod old; mod new;
struct R(u64);
impl R { fn n(&mut self, k: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) % k } }
fn b(r: &mut R) -> Bounds { let low = if r.n(20)==0 {u64::MAX - r.n(3)} else {r.n(12)}; let high = if r.n(4)==0 {None} else {Some(low.saturating_add(r.n(9)))}; Bounds{low,high} }
fn narrower(r: &mut R, v: Bounds) -> Bounds { let mut w=v; if r.n(2)==0 { w.low = w.low.saturating_add(r.n(3)); } if r.n(2)==0 { if let Some(h)=w.high { w.high=Some(h.saturating_sub(r.n(3))) } else { w.high=Some(w.low.saturating_add(r.n(12))) } } w }
#[derive(Clone)] struct St { o: old::Orders, n: new::Orders, vo: Vec<Bounds>, vn: Vec<Bounds> }
fn sync_o(s: &mut St) -> bool { for at in 0..s.vo.len() { let v=s.vo[at]; if v.is_nothing(){continue} let w=v.and(s.o.bounds(at)); if w.is_nothing(){return false} s.vo[at]=w } true }
fn sync_n(s: &mut St) -> bool { if s.n.is_settled(){return true} for at in s.n.moved() { if at>=s.vn.len(){break} let v=s.vn[at]; if v.is_nothing(){continue} let w=v.and(s.n.bounds(at)); if w.is_nothing(){return false} s.vn[at]=w } s.n.settle(); true }
fn main() {
  let mut r=R(88172645463325252); let (mut steps, mut fails, mut diffs)=(0u64,0u64,0u64); let mut shown=0;
  for case in 0..400000u64 {
    let n = 2 + r.n(6) as usize; let mut vals: Vec<Bounds>=(0..n).map(|_| b(&mut r)).collect();
    if r.n(8)==0 { let k=r.n(n as u64) as usize; vals[k]=Bounds::NOTHING }
    let mut s=St{o:old::Orders::top(n),n:new::Orders::top(n),vo:vals.clone(),vn:vals.clone()};
    for (i,v) in vals.iter().enumerate(){ if !v.is_nothing(){ s.o.introduce(i,*v); s.n.introduce(i,*v);} }
    let mut rel=false; for _ in 0..r.n(4) { let x=r.n(n as u64) as usize; let y=r.n(n as u64) as usize; if x!=y && !vals[x].is_nothing() && !vals[y].is_nothing() { let d=r.n(7) as i128-3; s.o.assume(old::Constraint::difference(x,y,d)); s.n.assume(new::Constraint::difference(x,y,d)); rel=true; } }
    let (a,bb)=(s.o.close(),(!rel||s.n.close())); assert_eq!(a,bb,"close");
    if !a {continue}
    let mut ok=(sync_o(&mut s),sync_n(&mut s)); let mut log=vec![];
    let mut other=s.clone();
    for _ in 0..r.n(14) {
      let bad = ok.0!=ok.1 || s.vo!=s.vn || (0..n).any(|x| (0..n).any(|y| x!=y && s.o.get(x,y)!=s.n.get(x,y))) || (0..n).any(|x| s.o.bounds(x)!=s.n.bounds(x));
      if bad { diffs+=1; if shown<5 { shown+=1; println!("case {case} n {n} {ok:?} {log:?}\n old {:?}\n new {:?}\n vals {vals:?}\n {:?}", s.vo, s.vn, s.o); } break }
      if !ok.0 { fails+=1; break }
      steps+=1;
      let x=r.n(n as u64) as usize; let y=(x+1+r.n(n as u64-1) as usize)%n; if s.vo[x].is_nothing()||s.vo[y].is_nothing(){continue}
      match r.n(7) {
        0|1 => { let d=r.n(7) as i128-3; log.push(format!("add {x} {y} {d}")); let (p,q)=(s.o.add(old::Constraint::difference(x,y,d)),s.n.add(new::Constraint::difference(x,y,d))); ok=(p&&sync_o(&mut s),q&&sync_n(&mut s)); }
        2 => { let w=narrower(&mut r,s.vo[x]); if w.is_nothing(){continue} log.push(format!("narrow {x} {w:?}")); s.vo[x]=w; s.vn[x]=w; let (p,q)=(s.o.narrow(x,w),s.n.narrow(x,w)); ok=(p&&sync_o(&mut s),q&&sync_n(&mut s)); }
        3|4 => { let w=if r.n(2)==0 {b(&mut r)} else {Bounds::ANY}; log.push(format!("fresh {x} {w:?}")); s.vo[x]=w; s.vn[x]=w; s.o.forget(x); s.n.forget(x); s.o.introduce(x,w); s.n.introduce(x,w);
            if r.n(4)!=0 { let l=r.n(5) as i128-2; let (least,most)=match r.n(4){0=>(Some(l),Some(l)),1=>(Some(l),None),2=>(None,Some(l)),_=>(Some(l),Some(l+1))}; log.push(format!("assign {x} {y} {least:?} {most:?}"));
              let (p,q)=(s.o.assign(x,y,least,most),s.n.assign(x,y,least,most)); let (p2,q2)=(!p||sync_o(&mut s),!q||sync_n(&mut s)); ok=(p&&p2,q&&q2); } }
        5 => { log.push("save".into()); other=s.clone(); }
        _ => { log.push("join".into()); s.o.join(&other.o); s.n.join(&other.n); for i in 0..n { s.vo[i]=s.vo[i].or(other.vo[i]); s.vn[i]=s.vn[i].or(other.vn[i]); } }
      }
    }
  }
  println!("steps {steps} infeasible {fails} differ {diffs}");
}
