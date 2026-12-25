From Stdlib Require Import Extraction ExtrOcamlBasic.
From Sailspan.Checker Require Import CertCheck.

Extraction Language OCaml.
(* Keep N and positive as binary constructors. Native OCaml int cannot
   represent the whole unsigned 64-bit domain. *)
Set Extraction Output Directory ".".
Extraction "Check.ml" cert_check.
