# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jaroslav Krizek’s OEIS A245786 conjecture on greatest common divisor records

## Original statement

    Suppose $n$ is a positive integer and $k(n)$ is an integer. Must the following inequality hold for every positive integer $m<n$?
    $$
    \gcd(\sigma(n),n)>\gcd(\sigma(m),m)
    $$

## Source or original work

    Jaroslav Krizek, The On-Line Encyclopedia of Integer Sequences, A245786 (August 15, 2014), third comment. The record sequence is OEIS A216793, contributed by Michel Marcus.

## Definitions and assumptions

    For a positive integer $n$, let $\tau(n)$ count its positive divisors and let $\sigma(n)$ be their sum. Define
    $$
    k(n)=\frac{n}{\tau(n)}+\frac{\sigma(n)}{n}\in\mathbb{Q}.
    $$
