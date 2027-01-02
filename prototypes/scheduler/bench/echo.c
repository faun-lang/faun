// A hand-written loop over epoll. A write that would wait keeps the rest in the connection.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <unistd.h>

struct connection { int fd; int start, end; char bytes[4096]; };

static void finish(struct connection *c) { close(c->fd); free(c); }

static void go_on(int queue, struct connection *c) {
  for (;;) {
    while (c->start < c->end) {
      ssize_t n = send(c->fd, c->bytes + c->start, c->end - c->start, MSG_NOSIGNAL);
      if (n < 0) {
        struct epoll_event e = {.events = EPOLLOUT, .data.ptr = c};
        epoll_ctl(queue, EPOLL_CTL_MOD, c->fd, &e);
        return;
      }
      c->start += n;
      if (c->start == c->end) {
        c->start = c->end = 0;
        return;  // Level-triggered, so more input is reported again.
      }
    }
    ssize_t n = recv(c->fd, c->bytes, sizeof c->bytes, 0);
    if (n == 0) return finish(c);
    if (n < 0) return;
    c->end = n;
  }
}

int main(void) {
  int listener = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0), one = 1;
  setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(9000),
                           .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  if (bind(listener, (void *)&at, sizeof at) || listen(listener, 1024)) return 1;
  int queue = epoll_create1(0);
  struct epoll_event e = {.events = EPOLLIN, .data.ptr = NULL}, events[64];
  epoll_ctl(queue, EPOLL_CTL_ADD, listener, &e);
  for (;;) {
    int count = epoll_wait(queue, events, 64, -1);
    for (int i = 0; i < count; i++) {
      struct connection *c = events[i].data.ptr;
      if (c) {
        if (events[i].events & EPOLLOUT) {
          struct epoll_event in = {.events = EPOLLIN, .data.ptr = c};
          epoll_ctl(queue, EPOLL_CTL_MOD, c->fd, &in);
        }
        go_on(queue, c);
        continue;
      }
      int fd = accept4(listener, NULL, NULL, SOCK_NONBLOCK);
      if (fd < 0) continue;
      c = malloc(sizeof *c);
      c->fd = fd;
      c->start = c->end = 0;
      e.data.ptr = c;
      epoll_ctl(queue, EPOLL_CTL_ADD, fd, &e);
    }
  }
}
