# PUB01 — word and joint reading examples

**Source:** the unnumbered key result and worked witness immediately after Theorem 5, `PUB01/paper.tex`, lines 288–296. **Status:** their exact finite arithmetic and recovery claims are Lean checked.

## Simultaneous readings modulo 12

For $r$ modulo 12, put $A(r)=3r$ and $B(r)=4r$. The first reading has four possible values and the second has three. Together they recover every state because

$$B(r)-A(r)=(4-3)r=r\pmod{12}.$$

The checked joint map $r\mapsto(A(r),B(r))$ is therefore injective. Composing the multipliers gives $3(4r)=12r=0\pmod{12}$ for every state. The paired readings both use the original $r$; their composition feeds one output into the next multiplier.

## A present word can hide a future distinction

In base ten modulo 843, states 179 and 185 both print the present two-digit word 21. After the two-digit update, their next two-digit words are 23 and 94. Their present three-digit words are 212 and 219. Lean checks these four integer-quotient calculations and the combined witness: equal present two-digit words with unequal next two-digit words.

This example shows why a projected current word alone can lose future-relevant state information. It is an existence witness for this modulus and these states, not a universal collision claim.

## Exact Lean correspondence

| Source step | Checked declaration |
| --- | --- |
| Four and three individual reading values | `modulo12_first_image_card`; `modulo12_second_image_card` |
| Recovery $r=B(r)-A(r)$ and injective pair | `modulo12_joint_recovery`; `modulo12_joint_injective` |
| Composed multiplication is zero | `modulo12_composed_zero` |
| Equal present two-digit word 21 | `modulo843_same_two_digit_word` |
| Next words 23 and 94 | `modulo843_next_two_digit_words` |
| Present three-digit words 212 and 219 | `modulo843_three_digit_words` |
| Same present word, different future word | `modulo843_hidden_future_witness` |

**Code:** `Continuance/NumberOcean/WordExamples.lean`. The finite cardinalities and concrete quotient values are kernel-checked closed computations; the joint inverse is proved algebraically. Independent mathematical review remains open.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Word resolution and joint recovery proof|Theorem 5 proof]] · [[00 - Proof Packages|All proof packages]]
