# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Czartowski–Braun–Życzkowski Conjecture 1 on the complementary map-entropy frontier for qutrits

## Original statement

    Let $V\colon\mathbb C^3\to\mathbb C^3_B\otimes\mathbb C^3_E$ be a Stinespring isometry. Define the channel $\Phi_V(X)=\operatorname{Tr}_E(VXV^\dagger)$ and its complement $\widetilde\Phi_V(X)=\operatorname{Tr}_B(VXV^\dagger)$. For a channel $\Psi$ on a qutrit, its map entropy $S_{\mathrm{map}}(\Psi)$ is the von Neumann entropy of $(\operatorname{id}\otimes\Psi)(|\Omega\rangle\langle\Omega|)$, where $|\Omega\rangle=3^{-1/2}\sum_{i=1}^3 |i\rangle\otimes|i\rangle$. Write $s_V=S_{\mathrm{map}}(\Phi_V)$ and $t_V=S_{\mathrm{map}}(\widetilde\Phi_V)$. Let $A_3$ be the set of pairs $(s_V,t_V)$ over all such $V$.
    
    For $a\in[0,1/3]$, set $h(a)=H(a,1-a)$ and $g(a)=H(1/3+a,1/3,1/3-a)$, where $H(p_1,\dots,p_k)=-\sum_{i=1}^k p_i\log p_i$. The conjectured lower frontier consists of $(h(a),g(a))$ and its reflection $(g(a),h(a))$. Prove that for every such isometry $V$ and every $a\in[0,1/3]$,
    $$
    s_V\le h(a)\ \Longrightarrow\ t_V\ge g(a),
    \qquad
    t_V\le h(a)\ \Longrightarrow\ s_V\ge g(a).
    $$
    Prove also that for every such $a$ both pairs $(h(a),g(a))$ and $(g(a),h(a))$ are attained by admissible isometries.
    
    In arXiv v1, Eq. (20) prints $a-1/3$ where the displayed Kraus operators give $1/3-a$. The two endpoints of the parameter interval are included using the boundary points described on the same page.

## Source or original work

    Jakub Czartowski, Daniel Braun and Karol Życzkowski, Trade–off relations for operation entropy of complementary quantum channels, arXiv:1908.03492v1 (9 August 2019), Conjecture 1.

## Definitions and assumptions

    The input, output, and Stinespring environment each have dimension $3$. The isometry condition is $V^\dagger V=I_3$. All such isometries are allowed, including those yielding channels with fewer than three nonzero Kraus operators. Logarithms are natural and $0\log 0=0$.
