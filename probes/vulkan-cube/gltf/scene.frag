#version 450
layout(location = 0) in vec2 texcoord;
layout(location = 0) out vec4 pixel;
#ifdef INSTANCED
layout(location = 1) flat in vec4 instance_tint;
#endif

#ifdef INDIRECT
layout(location = 1) flat in uint material_id;
#define SLOT(n) layout(set = 2, binding = n) uniform sampler2D texture_##n;
SLOT(0) SLOT(1) SLOT(2) SLOT(3) SLOT(4) SLOT(5) SLOT(6) SLOT(7)
SLOT(8) SLOT(9) SLOT(10) SLOT(11) SLOT(12) SLOT(13) SLOT(14) SLOT(15)
layout(set = 2, binding = 16, std430) readonly buffer MaterialTable { vec4 factors[16]; } table;

vec3 sample_color() {
    // Compute derivatives before selecting a sampler in non-uniform control flow.
    vec2 dx = dFdx(texcoord), dy = dFdy(texcoord);
#define SAMPLE(n) case n: return textureGrad(texture_##n, texcoord, dx, dy).rgb;
    switch (material_id) {
      SAMPLE(0) SAMPLE(1) SAMPLE(2) SAMPLE(3) SAMPLE(4) SAMPLE(5) SAMPLE(6) SAMPLE(7)
      SAMPLE(8) SAMPLE(9) SAMPLE(10) SAMPLE(11) SAMPLE(12) SAMPLE(13) SAMPLE(14) SAMPLE(15)
    }
    return vec3(0.0);
}
#else
layout(set = 2, binding = 0) uniform sampler2D base_color;
layout(set = 3, binding = 0, std140) uniform Material { vec4 factor; } material;
#endif

void main() {
#ifdef INDIRECT
    vec3 color = sample_color() * table.factors[material_id].rgb;
#else
    vec3 color = textureGrad(base_color, texcoord, dFdx(texcoord), dFdy(texcoord)).rgb * material.factor.rgb;
#endif
#ifdef INSTANCED
    color *= instance_tint.rgb;
#endif
    vec3 linear = clamp(color, 0.0, 1.0);
    vec3 display = mix(1.055 * pow(linear, vec3(1.0 / 2.4)) - 0.055, linear * 12.92,
                       lessThanEqual(linear, vec3(0.0031308)));
    pixel = vec4(display, 1.0);
}
