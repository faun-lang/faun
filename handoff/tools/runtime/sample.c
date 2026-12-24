/* sample: run a program and stop it every half millisecond to read where it is. No counters needed.
   sample OUT CMD ARGS...    writes one address a line */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <fcntl.h>
static unsigned long at[1 << 22];
int main(int c, char **v) {
    size_t n = 0;
    pid_t p = fork();
    if (!p) { ptrace(PTRACE_TRACEME, 0, 0, 0); dup2(open("/dev/null", O_WRONLY), 1); execv(v[2], v + 2); _exit(9); }
    int s; waitpid(p, &s, 0);
    ptrace(PTRACE_CONT, p, 0, 0);
    struct timespec t = {0, 500000};
    for (;;) {
        nanosleep(&t, 0);
        if (kill(p, SIGSTOP)) break;
        if (waitpid(p, &s, 0) < 0 || WIFEXITED(s) || WIFSIGNALED(s)) break;
        struct user_regs_struct r;
        if (!ptrace(PTRACE_GETREGS, p, 0, &r) && n < 1 << 22) at[n++] = r.rip;
        ptrace(PTRACE_CONT, p, 0, WSTOPSIG(s) == SIGSTOP || WSTOPSIG(s) == SIGTRAP ? 0 : WSTOPSIG(s));
    }
    FILE *o = fopen(v[1], "w");
    for (size_t i = 0; i < n; i++) fprintf(o, "%lx\n", at[i]);
    fclose(o);
}
