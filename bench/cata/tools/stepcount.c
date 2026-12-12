// stepcount: run a static binary under ptrace single-step and print, per
// instruction address, how many times it executed ("count<TAB>hexaddr").
// Usage: stepcount ./prog > counts.tsv
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <unistd.h>
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <sys/user.h>

#define CAP (1u << 22)
static uint64_t keys[CAP];
static uint64_t vals[CAP];

static void bump(uint64_t a) {
  uint64_t h = (a * 0x9E3779B97F4A7C15ull) & (CAP - 1);
  while (keys[h] && keys[h] != a) h = (h + 1) & (CAP - 1);
  keys[h] = a;
  vals[h]++;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: stepcount prog\n"); return 2; }
  pid_t p = fork();
  if (p == 0) {
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    freopen("/dev/null", "w", stdout);
    execv(argv[1], argv + 1);
    _exit(127);
  }
  int st;
  waitpid(p, &st, 0);
  uint64_t total = 0;
  while (1) {
    struct user_regs_struct r;
    ptrace(PTRACE_GETREGS, p, 0, &r);
    bump(r.rip);
    total++;
    if (ptrace(PTRACE_SINGLESTEP, p, 0, 0) < 0) break;
    waitpid(p, &st, 0);
    if (WIFEXITED(st)) { fprintf(stderr, "exit %d, %llu instructions\n", WEXITSTATUS(st), (unsigned long long)total); break; }
  }
  for (uint64_t i = 0; i < CAP; i++)
    if (keys[i]) printf("%llu\t%llx\n", (unsigned long long)vals[i], (unsigned long long)keys[i]);
  return 0;
}
