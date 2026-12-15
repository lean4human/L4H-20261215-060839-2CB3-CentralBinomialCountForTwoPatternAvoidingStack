# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Central binomial counts for Zhao’s stack avoiding 1-23 and 23-1

## Original statement

    Let $\sigma_1=1\underline{23}$ and $\sigma_2=\underline{23}1$. Is Zhao’s Table 4 conjecture true for every positive integer $n$?
    $$
    \left|\operatorname{Sort}_n(\operatorname{SC}_{\sigma_1,\sigma_2})\right|
    = \binom{2n-2}{n-1}.
    $$

## Source or original work

    William Zhao, Stack-sorting with stacks avoiding vincular patterns, arXiv:2410.17057v1 (2024). Section 5, page 21, Table 4, A000984 row and the following conjecture sentence.

## Definitions and assumptions

    The stack is read from top to bottom. An occurrence of $1\underline{23}$ has relative order $123$ with its last two entries adjacent. An occurrence of $\underline{23}1$ has relative order $231$ with its first two entries adjacent.
    
    The right-greedy map $\operatorname{SC}_{\sigma_1,\sigma_2}$ reads the input from left to right. It pushes the next entry if the resulting stack avoids both patterns. Otherwise it pops the top entry to the output and tries the same input entry again. Once the input is exhausted, it drains the stack into the output. The sorting class $\operatorname{Sort}_n(\operatorname{SC}_{\sigma_1,\sigma_2})$ consists of inputs in $\mathfrak{S}_n$ whose output avoids classical $231$, with no adjacency requirement.
