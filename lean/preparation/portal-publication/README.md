# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positivity of the symmetrized Schur product over C*-algebras

## Original statement

    Which complex $C^*$-algebras $\mathcal A$ have the following property in every matrix size? If $M=(m_{jk})$ and $N=(n_{jk})$ are positive matrices of the same size over $\mathcal A$, their symmetrized Schur product $M\circ N$ is positive. Its entries are
    $$
    (M\circ N)_{jk}=\tfrac12\bigl(m_{jk}n_{jk}+n_{jk}m_{jk}\bigr).
    $$
    With the positivity condition below, the classification expressed by the Lean target is that every complex $C^*$-algebra has this property.

## Source or original work

    K. Mahesh Krishna, 2021 preprint on the Schur product theorem, the Pólya–Szegő–Rudin question and Novak’s conjecture. Section Two, page five, Question Two dot Six. The definitions are on pages three and four.

## Definitions and assumptions

    The algebra $\mathcal A$ may be unital or nonunital. The size $n$ ranges over the natural numbers, with the condition vacuous for the empty matrix. A matrix $M\in M_n(\mathcal A)$ is positive if $m_{jk}^*=m_{kj}$ for all indices and
    $$
    \sum_{j=1}^{n}\sum_{k=1}^{n}m_{jk}v_kv_j^*\in\mathcal A_+
    \qquad\text{for every }v\in\mathcal A^n .
    $$
    Here $\mathcal A_+=\{b^*b:b\in\mathcal A\}$ is the positive cone.
