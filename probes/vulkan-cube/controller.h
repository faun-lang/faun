#ifndef NOGFX_CONTROLLER_H
#define NOGFX_CONTROLLER_H

#include <SDL3/SDL.h>

static bool controller_send(SDL_Process *controller, Uint8 key) {
    SDL_IOStream *input = SDL_GetProcessInput(controller);
    return input && SDL_WriteIO(input, &key, 1) == 1;
}

static bool controller_read(SDL_Process *controller, void *data, size_t size) {
    SDL_IOStream *output = SDL_GetProcessOutput(controller);
    if (!output) return false;
    Uint8 *bytes = data;
    size_t ready = 0;
    const Uint64 deadline = SDL_GetTicks() + 1000;
    while (ready < size) {
        const size_t received = SDL_ReadIO(output, bytes + ready, size - ready);
        ready += received;
        if (received) continue;
        if (SDL_GetIOStatus(output) != SDL_IO_STATUS_NOT_READY || SDL_GetTicks() >= deadline)
            return SDL_SetError("Faun controller response was incomplete");
        SDL_Delay(1);
    }
    return true;
}

static void controller_stop(SDL_Process *controller) {
    controller_send(controller, 'q');
    const Uint64 until = SDL_GetTicks() + 100;
    while (!SDL_WaitProcess(controller, false, NULL)) {
        if (SDL_GetTicks() >= until) {
            SDL_KillProcess(controller, true);
            SDL_WaitProcess(controller, true, NULL);
            break;
        }
        SDL_Delay(1);
    }
    SDL_DestroyProcess(controller);
}

#endif
