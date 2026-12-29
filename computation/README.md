# Signs at `q = 7.578` and `q = 7.579`

`verify_box_signs.py` belongs to the informal proof that the concavity fails for `q > q_*`, where `q_*` lies between 7.578
and 7.579. It is not connected with the Lean proofs, and the Lean theorems do not use it.

Run `python verify_box_signs.py` (Python 3.10 or later, standard library only, less than a minute, without `-O`). Expected output:

```
q = 3789/500   midpoint * 10^9 (floor) = -797762
enclosure * 10^9 (outward) = -1343260 -252263
q = 7579/1000   midpoint * 10^9 (floor) = 3408700
enclosure * 10^9 (outward) = 2863202 3954199
Both signs certified.
```

Multiplied by `10^9`, the first line for each `q` gives the midpoint sum and the second line the enclosure of the integral. The
program checks the evaluation at the grid points and the final comparison. The bound for the error of the midpoint rule
is entered as a formula; its proof is in the paper and is not checked by the program.
