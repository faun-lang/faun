#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { MaxDraws = 64, Header = 8, DrawBytes = 21 };

static void f32(unsigned char *out, float number) {
    uint32_t bits;
    memcpy(&bits, &number, sizeof bits);
    for (unsigned i = 0; i < 4; ++i)
        out[i] = (unsigned char)(bits >> (8 * i));
}

static int write_all(const unsigned char *data, size_t size) {
    while (size > 0) {
        ssize_t written = write(STDOUT_FILENO, data, size);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) return 0;
        data += written;
        size -= (size_t)written;
    }
    return 1;
}

static int count(const char *text, unsigned *out) {
    if (*text < '0' || *text > '9') return 0;
    char *end;
    errno = 0;
    unsigned long value = strtoul(text, &end, 10);
    if (errno || *end || value > 100000000) return 0;
    *out = (unsigned)value;
    return 1;
}

int main(int argc, char **argv) {
    unsigned frames, draws;
    if (argc != 3 || !count(argv[1], &frames) || !count(argv[2], &draws) || draws > MaxDraws)
        return 2;

    unsigned char frame[Header + MaxDraws * DrawBytes] = {'N', 'G', 'F', '1', 9, 14, 22, draws};
    for (unsigned remaining = frames; remaining > 0; --remaining) {
        float yaw = (float)remaining * 0.037f;
        unsigned char *out = frame + Header;
        for (unsigned draw = draws; draw > 0; --draw, out += DrawBytes) {
            out[0] = 1;
            f32(out + 1, yaw);
            f32(out + 5, 0.5f);
            f32(out + 9, (float)draw * 0.01f);
            f32(out + 13, 0.0f);
            f32(out + 17, 0.65f);
        }
        if (!write_all(frame, Header + draws * DrawBytes)) return 1;
    }
    return 0;
}
