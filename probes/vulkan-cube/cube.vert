#version 450

layout(set = 1, binding = 0, std140) uniform Draw {
    vec4 pose;
    vec4 placement;
} args;
layout(location = 0) out vec2 uv;
layout(location = 1) flat out vec3 color;

const vec2 corners[6] = vec2[6](
    vec2(-1,-1), vec2(1,-1), vec2(1,1),
    vec2(-1,-1), vec2(1,1), vec2(-1,1)
);
const vec3 colors[6] = vec3[6](
    vec3(.17,.70,.94), vec3(.92,.31,.32), vec3(.45,.81,.42),
    vec3(.93,.54,.22), vec3(.64,.44,.93), vec3(.93,.80,.36)
);

const vec2 triangle[3] = vec2[3](vec2(-1,-1), vec2(1,-1), vec2(0,1));

void main() {
    if (args.pose.w == 0.0) {
        vec2 vertex = triangle[gl_VertexIndex];
        gl_Position = vec4(vertex * args.placement.z * vec2(0.65 / args.pose.z, 0.65)
                           + args.placement.xy, 0.6, 1.0);
        uv = vertex * 0.5 + 0.5;
        color = vec3(.20, .75, .95);
        return;
    }
    int face = gl_VertexIndex / 6;
    vec2 corner = corners[gl_VertexIndex % 6];
    float side = face % 2 == 0 ? 1.0 : -1.0;
    vec3 p = vec3(corner, side);
    if (face / 2 == 1) p = p.zxy;
    if (face / 2 == 2) p = p.yzx;

    float a = args.pose.x;
    float b = args.pose.y;
    p.xz = mat2(cos(a), -sin(a), sin(a), cos(a)) * p.xz;
    p.yz = mat2(cos(b), -sin(b), sin(b), cos(b)) * p.yz;
    float z = p.z + 5.0;
    vec2 clip = vec2(2.1 * p.x / args.pose.z, 2.1 * p.y) * args.placement.z;
    gl_Position = vec4(clip + args.placement.xy * z, 1.02 * z - 1.02, z);
    uv = (corner + 1.0) * 0.5;
    color = colors[face];
}
