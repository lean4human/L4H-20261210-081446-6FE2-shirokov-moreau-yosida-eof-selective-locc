# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shirokov’s Moreau–Yosida approximation of entanglement of formation under finite-dimensional, finite-round selective LOCC

## Original statement

    For positive integers $a,b$, consider density states on $\mathcal H_{AB}=\mathbb C^a\otimes\mathbb C^b$. The entanglement of formation is
    $$
    E_F(\sigma)=\inf_{\sigma=\sum_j q_j|\psi_j\rangle\langle\psi_j|}\sum_j q_j S\!\left(\operatorname{Tr}_B|\psi_j\rangle\langle\psi_j|\right),
    $$
    where the infimum ranges over all finite ensembles of unit vectors with probabilities $q_j$, and $S$ is the von Neumann entropy with natural logarithms. For $\lambda>0$, define the Moreau–Yosida approximation
    $$
    E_F^\lambda(\rho)=\inf_{\sigma\in\mathfrak S(\mathcal H_{AB})}
    \left(E_F(\sigma)+\frac{\|\rho-\sigma\|_1}{2\lambda}\right).
    $$
    
    For every $a,b,\lambda$ as above, every input density state $\rho$, and every finite-round protocol of selective local operations and classical communication (LOCC) on the fixed local spaces, let $p_i$ and $\rho_i$ denote the probabilities and normalized density states of its terminal outcomes. Does the following inequality always hold?
    $$
    \sum_i p_iE_F^\lambda(\rho_i)\le E_F^\lambda(\rho).
    $$

## Source or original work

    M. E. Shirokov, The Moreau-Yosida approximation of the EoF: basic properties and accuracy estimates, arXiv:2609.30246v1, 24 September 2026. §7, printed and PDF p. 20, heading and first paragraph. The finite-dimensional convex roof is Eq. (1), p. 2, and the approximation is Eq. (13), p. 6, with the unsquared-norm convention in footnote 7, p. 7.

## Definitions and assumptions

    The states are positive semidefinite matrices of trace one. The penalty uses the unsquared trace norm $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$. A protocol is a finite tree of local Kraus instruments conditioned on earlier classical outcomes. At each node the acting party’s operators satisfy $\sum_{i,j}K_{ij}^\dagger K_{ij}=I$, with the sum over $j$ grouping the Kraus operators for outcome $i$. The operators act as the identity on the other party. The unnormalized matrix at leaf $i$ is $p_i\rho_i$, with $p_i\ge 0$ and $\sum_i p_i=1$. At a zero-probability leaf any normalized density state may be assigned.
