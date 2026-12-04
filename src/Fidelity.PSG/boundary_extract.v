From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From RelationalParsing Require Import FarscapeBoundary.
Extraction "boundary_desc.ml"
  FarscapeBoundary.abi_width_bits_of_tag
  FarscapeBoundary.borrow_step
  FarscapeBoundary.owned_step.
