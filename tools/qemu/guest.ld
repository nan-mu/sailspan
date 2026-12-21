ENTRY(_start)
MEMORY { ram (rwx) : ORIGIN = 0x80000000, LENGTH = 1M }
SECTIONS {
  .text : { KEEP(*(.boot)) *(.text .text.*) } > ram
  .rodata : { *(.rodata* .srodata*) } > ram
  .data : { *(.data* .sdata* .got*) } > ram
  .bss (NOLOAD) : { *(.bss* .sbss* COMMON) } > ram
}
