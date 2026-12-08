#version 450
layout(location = 0) in vec2 texcoord;
layout(location = 0) out vec4 pixel;
#ifdef SHADOWED
layout(location = 1) in vec4 light_clip;
layout(location = 2) flat in float shadow_enabled;
layout(location = 3) in vec3 world_position;
layout(set = 2, binding = 1) uniform sampler2DShadow shadow_map;

float visibility() {
    vec3 p = light_clip.xyz / light_clip.w;
    // SDL's clip-space Y points up; sampled texture Y points down.
    vec2 uv = p.xy * vec2(0.5, -0.5) + 0.5;
    if (shadow_enabled < 0.5 || any(lessThan(uv, vec2(0.0))) ||
        any(greaterThan(uv, vec2(1.0))) || p.z < 0.0 || p.z > 1.0)
        return 1.0;
    return textureLod(shadow_map, vec3(uv, p.z - 0.0015), 0.0);
}
#endif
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
#ifdef SHADOWED
    // Simple face contrast makes the demo's geometry readable; this is
    // not glTF normal or PBR material support.
    vec3 normal = abs(normalize(cross(dFdx(world_position), dFdy(world_position))));
    color *= (0.58 + 0.42 * normal.z + 0.17 * normal.y) * mix(0.27, 1.0, visibility());
#endif
    vec3 linear = clamp(color, 0.0, 1.0);
    vec3 display = mix(1.055 * pow(linear, vec3(1.0 / 2.4)) - 0.055, linear * 12.92,
                       lessThanEqual(linear, vec3(0.0031308)));
    pixel = vec4(display, 1.0);
}
