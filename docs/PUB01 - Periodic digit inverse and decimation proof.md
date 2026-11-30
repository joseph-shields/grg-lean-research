# PUB01 — periodic digit inverse and decimation

**Source:** frozen `paper.tex`, lines 437–441. **Status:** the displayed complete-cycle inverse and a concrete frequency-aliasing example are Lean checked.

## Recovering a remainder from a whole digit cycle

Let a positive-length periodic cycle of canonical remainders satisfy the actual one-digit update, with base $\beta>1$, modulus $q>0$ and period $L$. The emitted digit at index $n$ is the quotient in

$$\beta r_n=q d_n+r_{n+1}.$$

Read all $L$ digits beginning at index $n$. Their ordinary positional word is

$$W_L(n)=\sum_{j=0}^{L-1}\beta^{L-1-j}d_{n+j}.$$

`digit_window_is_word` proves this equality from the actual one-digit cycle and the checked word-concatenation law. The quotient/remainder balance after $L$ digits is $qW_L(n)+r_{n+L}=\beta^Lr_n$. Periodicity gives $r_{n+L}=r_n$. Since $\beta^L-1>0$, Lean solves this exact rational equation as

$$r_n=\frac{q}{\beta^L-1}\sum_{j=0}^{L-1}\beta^{L-1-j}d_{n+j}.$$

This is `periodic_digit_inverse`. It holds at **every circular starting index** and for any genuine period, even if that period is not minimal. The equality uses the complete set of digits in that period; it does not claim that one digit determines the remainder.

## What every-second sampling changes

For the paper's binary $1/65$ example, the complete cycle has twelve distinct states. Reading only every second original state gives the six distinct states

$$1,4,16,64,61,49,$$

then repeats. `binary65_even_sample_period_six`, `binary65_even_sample_states` and `binary65_even_sample_states_nodup` check this actual sampled cycle. At those even positions, complex Fourier phases for harmonics $j$ and $j+6$ agree at **every** sample: $e^{-2\pi i(2n)(j+6)/12}=e^{-2\pi i(2n)j/12}$. `binary65_even_sample_alias` checks this equality using the same negative-exponent character as the DFT proof. Thus the sampled positions cannot distinguish those two harmonics. This is a concrete aliasing witness for the source's “may alias” warning, not a claim that every decimation aliases every pair.

| Printed clause | Checked evidence |
| --- | --- |
| Positional weighted digit sum is the actual whole-cycle word | `digit_window_succ`, `digit_window_is_word` |
| Displayed rational inverse at every starting index | `periodic_digit_inverse` |
| Decimation changes the sample cycle | `binary65_even_sample_period_six`, `binary65_even_sample_states_nodup` |
| Frequencies can alias after decimation | `binary65_even_sample_alias` |

**Code:** `Continuance/NumberOcean/PeriodicDigitInverse.lean`. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Invertible sliding-word transfer proof|Theorem 9]] · [[PUB01 - Proof Package|PUB01 result map]]
