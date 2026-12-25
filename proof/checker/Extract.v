From Stdlib Require Import Extraction ExtrOcamlBasic.
From Sailspan.Checker Require Import CertCheck.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "Check.ml" cert_check.
