# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do compatible projective tests imply compatible quantum channels?

## Original statement

    Let $d\ge 1$ and let $\Phi,\Psi\colon M_d(\mathbb C)\to M_d(\mathbb C)$ be quantum channels. Suppose that for every pair of orthonormal bases $\mathbf e=(e_i)_{i=1}^{d}$ and $\mathbf f=(f_j)_{j=1}^{d}$ of $\mathbb C^d$, the two POVMs
    $$
    \bigl(\Phi^*(|e_i\rangle\langle e_i|)\bigr)_{i=1}^{d}
    \qquad\text{and}\qquad
    \bigl(\Psi^*(|f_j\rangle\langle f_j|)\bigr)_{j=1}^{d}
    $$
    are compatible. Zhang and Nechita conjectured that $\Phi$ and $\Psi$ are then compatible for every such pair of channels in every dimension. Does the implication hold?

## Source or original work

    Qing-Hua Zhang and Ion Nechita, A Fisher information-based incompatibility criterion for quantum channels, Entropy 24(6), 805 (2022), arXiv:2204.09963v1. DOI 10.3390/e24060805. Section 4, Conjecture 4.6, page 7, immediately after Lemma 4.5. Definitions 3.1 and 4.1 specify channel and measurement compatibility.

## Definitions and assumptions

    Here $M_d(\mathbb C)$ denotes the algebra of complex $d\times d$ matrices. A channel is a complex-linear map that preserves the trace and is completely positive, meaning that each of its finite tensor amplifications by an identity map takes positive semidefinite matrices to positive semidefinite matrices. The superscript $*$ on a channel denotes its Hilbert–Schmidt adjoint. The operator $|v\rangle\langle v|$ is the orthogonal projector onto a unit vector $v$.
    
    A POVM is a finite family of positive semidefinite matrices summing to $I_d$. Two POVMs $(A_i)_i$ and $(B_j)_j$ are compatible if there is a POVM $(G_{ij})_{i,j}$ with $\sum_j G_{ij}=A_i$ for every $i$ and $\sum_i G_{ij}=B_j$ for every $j$.
    
    Two channels $\Phi$ and $\Psi$ are compatible if there is a joint channel $\Lambda\colon M_d(\mathbb C)\to M_d(\mathbb C)\otimes M_d(\mathbb C)$ such that
    $$
    \operatorname{Tr}_2\bigl(\Lambda(X)\bigr)=\Phi(X),\qquad
    \operatorname{Tr}_1\bigl(\Lambda(X)\bigr)=\Psi(X)
    \quad\text{for every }X\in M_d(\mathbb C).
    $$
    The subscript on each partial trace specifies the output factor being traced out.
