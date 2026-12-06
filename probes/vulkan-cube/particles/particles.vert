#version 450
layout(set = 0, binding = 0, std430) readonly buffer State { uvec4 particles[]; } state;
layout(location = 0) flat out vec3 tint;

const vec2 corners[6] = vec2[6](vec2(-1,-1), vec2(1,-1), vec2(1,1),
                                  vec2(-1,-1), vec2(1,1), vec2(-1,1));

void main() {
    uvec4 p = state.particles[gl_InstanceIndex];
    vec2 center = vec2(p.xy) / 512.0 - 1.0;
    vec2 pixel = corners[gl_VertexIndex] * vec2(0.004, 0.0055);
    gl_Position = vec4(center + pixel, 0.0, 1.0);
    tint = mix(vec3(.18,.80,.98), vec3(.96,.45,.55), float(p.z) / 17.0);
}
