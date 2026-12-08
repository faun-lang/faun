vec4 project(vec3 position, vec4 center_scale, vec4 angles_aspect) {
    vec3 p = (position - center_scale.xyz) * center_scale.w;
    float yaw = angles_aspect.x;
    float pitch = angles_aspect.y;
    p.xz = mat2(cos(yaw), -sin(yaw), sin(yaw), cos(yaw)) * p.xz;
    p.yz = mat2(cos(pitch), -sin(pitch), sin(pitch), cos(pitch)) * p.yz;
    return vec4(p.x / angles_aspect.z, p.y, 0.5 - p.z * 0.35, 1.0);
}
