// Sends 64 bytes on each of N connections and waits for them to come back, again and again.
// load N SECONDS: prints round trips per second and the 50th and 99th percentile in µs.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

enum { threads = 2, size = 64, buckets = 200000 };
static int connections, seconds;
static long done[threads], counts[threads][buckets];

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static void *run(void *arg) {
  long self = (long)arg;
  cpu_set_t cpus;
  CPU_ZERO(&cpus);
  CPU_SET(2 + self, &cpus);
  sched_setaffinity(0, sizeof cpus, &cpus);
  int mine = (connections + threads - 1 - self) / threads, queue = epoll_create1(0);
  struct { int fd, got; double sent; } *all = calloc(mine + 1, sizeof *all);
  char bytes[size] = {1};
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(9000),
                           .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  for (int i = 0; i < mine; i++) {
    all[i].fd = socket(AF_INET, SOCK_STREAM, 0);
    if (connect(all[i].fd, (void *)&at, sizeof at)) { perror("connect"); exit(1); }
    struct epoll_event e = {.events = EPOLLIN, .data.u32 = i};
    epoll_ctl(queue, EPOLL_CTL_ADD, all[i].fd, &e);
  }
  for (int i = 0; i < mine; i++) {
    all[i].sent = now();
    if (write(all[i].fd, bytes, size) != size) exit(1);
  }
  double start = now() + 0.5, end = start + seconds, time = 0;
  struct epoll_event events[64];
  while (mine && time < end) {
    int count = epoll_wait(queue, events, 64, 1000);
    if (count == 0) { fprintf(stderr, "stalled\n"); exit(1); }
    for (int i = 0; i < count; i++) {
      int c = events[i].data.u32;
      ssize_t n = read(all[c].fd, bytes, size - all[c].got);
      if (n <= 0) { fprintf(stderr, "closed\n"); exit(1); }
      if ((all[c].got += n) < size) continue;
      all[c].got = 0;
      time = now();
      if (time > start && time < end) {
        long us10 = (time - all[c].sent) * 1e7;
        counts[self][us10 < buckets ? us10 : buckets - 1]++;
        done[self]++;
      }
      all[c].sent = time;
      if (write(all[c].fd, bytes, size) != size) exit(1);
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  connections = atoi(argv[1]);
  seconds = atoi(argv[argc - 1]);
  pthread_t all[threads];
  for (long i = 0; i < threads; i++) pthread_create(&all[i], NULL, run, (void *)i);
  long total = 0;
  for (int i = 0; i < threads; i++) pthread_join(all[i], NULL), total += done[i];
  long seen = 0;
  double half = 0, most = 0;
  for (int b = 0; b < buckets; b++) {
    for (int i = 0; i < threads; i++) seen += counts[i][b];
    if (!half && seen * 2 >= total) half = b / 10.0;
    if (!most && seen * 100 >= total * 99) { most = b / 10.0; break; }
  }
  printf("%ld %.1f %.1f\n", total / seconds, half, most);
}
