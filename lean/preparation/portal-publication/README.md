# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Takahashi et al.’s open question on first-level SDP inexactness for weighted crown graphs

## Original statement

    Let $n\geq 3$ be an integer. On the $n+2$ qubits labelled $a,b,1,\ldots,n$, let $h_{ij}=\frac14(I-X_iX_j-Y_iY_j-Z_iZ_j)$ be the singlet projector on qubits $i,j$, where $X,Y,Z$ are the Pauli matrices. Consider the weighted crown-graph Hamiltonian
    $$
    H=xh_{ab}+\sum_{j=1}^{n}(h_{aj}+h_{bj}).
    $$
    Write $\lambda_{\max}(H)$ for its largest eigenvalue and $\mathrm{NPA}_1(\mathrm{Proj})$ for the level-one projector relaxation of this weighted instance, defined below.
    
    Prove that for every real $x$ satisfying
    $$
    \frac{(n+2)^2}{4(n+1)}<x<\frac{n+2}{3},
    $$
    one has
    $$
    \lambda_{\max}(H)<\mathrm{NPA}_1(\mathrm{Proj}).
    $$

## Source or original work

    Jun Takahashi, Chaithanya Rayudu, Cunlu Zhou, Robbie King, Kevin Thompson and Ojas Parekh, An SU(2)-symmetric Semidefinite Programming Hierarchy for Quantum Max Cut, arXiv:2307.15688v3, 9 April 2026. DOI 10.48550/arXiv.2307.15688. Appendix C.1, p. 33, Eq. (C1) and the final paragraph of the left column, immediately before p. 34. See also Eq. (C2), §IV B 1, pp. 14–15, Definition III.5 (pp. 6–7), Definition III.11 and Proposition III.12 (p. 9).

## Definitions and assumptions

    Let $V=\{a,b,1,\ldots,n\}$ and let $E=\{e\subseteq V:|e|=2\}$ consist of all unordered pairs of distinct vertices, including the zero-weight pairs. Set $w_{\{a,b\}}=x$, $w_{\{a,j\}}=w_{\{b,j\}}=1$ for $1\leq j\leq n$, and $w_{\{i,j\}}=0$ for distinct leaves.
    
    In the real level-one moment formulation, $M$ is a real symmetric positive semidefinite matrix indexed by $\{I\}\cup E$, constrained by $M_{I,I}=1$ and $M_{e,e}=M_{I,e}$ for every $e\in E$. For all $e,f\in E$ sharing exactly one vertex, write $g=e\mathbin{\triangle} f$ for their symmetric difference. Impose
    $$
    M_{e,f}+M_{f,e}=\frac{M_{I,e}+M_{I,f}-M_{I,g}}{2}.
    $$
    The value $\mathrm{NPA}_1(\mathrm{Proj})$ is the supremum of $\sum_{e\in E}w_e M_{I,e}$ over these matrices. Proposition III.12 identifies this real level-one value with the complex level-one projector SDP. Disjoint-pair commutation is automatic for a real symmetric moment matrix.
