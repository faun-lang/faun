ENTRY(_start)
SECTIONS {
  . = 0x400000 + 0x1000;
  .text : { *(.start) *(.text*) *(.rodata*) }
  . = 0x600000;
  .bss : { *(.data*) *(.bss*) *(COMMON) }
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) }
}
