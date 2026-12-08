#version 450
layout(location = 0) in vec2 texcoord;
layout(location = 0) out vec4 pixel;
layout(set = 2, binding = 0) uniform sampler2D base_color;
layout(set = 3, binding = 0, std140) uniform Material { vec4 factor; } material;

void main() {
    vec3 linear = clamp(texture(base_color, texcoord).rgb * material.factor.rgb, 0.0, 1.0);
    vec3 display = mix(1.055 * pow(linear, vec3(1.0 / 2.4)) - 0.055, linear * 12.92,
                       lessThanEqual(linear, vec3(0.0031308)));
    pixel = vec4(display, 1.0);
}
