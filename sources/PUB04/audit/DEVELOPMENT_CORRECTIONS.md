# Development correction

The first dedicated run passed 31 methods and failed one newly written test fixture.
The expected scalar determinant in test_04 was mistyped as -4,147,200.
Direct exact symbolic evaluation gives det(C)=2,304,000 in the declared row/column order.
The independent identity det(C)^2=det(D)/det(W) also gives 5,308,416,000,000.
The two exact inverse/orthogonality assertions already passed in that initial run.
No model equation, projector, probability, inverse, tolerance or theorem changed.
The incorrect expected scalar was corrected and the determinant-square control added.
The initial failed execution and source hashes are preserved in initial_fixture_failure.json/log.
