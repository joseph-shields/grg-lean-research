# Development diagnostics

The initial 34-method invocation had one structural SymPy equality failure: two differently expanded forms of the same two-plane information block were compared as object trees. The corrected test simplifies their difference and compares it to zero. No scientific formula or numerical tolerance changed. The initial JSON writer also encountered a NumPy integer in an enumerated rank list; the serializer now converts NumPy scalar metadata to Python scalars. The initial console record is preserved in `development_initial.log`.

An exploratory symbolic eigenvalue request for a radical-coefficient 5-by-5 matrix returned SymPy’s unsupported-root-domain error. The derivation and final test instead compare its exact characteristic polynomial to the explicit proposed factorization; this does not depend on a numerical root threshold.

The first manuscript compile required braces around the bold-normal macro in a dotted symbol. This was a LaTeX parsing repair, not a mathematical change. Its build log is retained separately.
