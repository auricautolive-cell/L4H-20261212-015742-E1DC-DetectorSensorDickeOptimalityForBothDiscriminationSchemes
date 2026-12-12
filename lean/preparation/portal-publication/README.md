# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A common optimal Dicke probe for minimum-error and unambiguous detector-sensor discrimination

## Original statement

    Let $l$ be any minimizer of $a_k(\theta)$ over $0\le k\le n$. For every such $l$, take any normalized Dicke probe $\phi$ whose squared amplitudes satisfy
    $$
    |\phi_x|^2 =
    \begin{cases}
    \binom{n}{l}^{-1},&x\in S_l,\\
    0,&x\notin S_l.
    \end{cases}
    $$
    The nonzero amplitudes may have arbitrary phases. Does the same $\phi$ attain the global optimum for both minimum-error discrimination and unambiguous discrimination?
    
    For minimum-error discrimination, optimize over global positive operator-valued measures with effects $M_i$ indexed by the sensors. They satisfy $M_i\succeq 0$ and $\sum_i M_i=I$. For a probe $\psi$, write $\psi_i$ for its final state when sensor $i$ fires. The error probability is
    $$
    1-\frac1n\sum_i\langle\psi_i,M_i\psi_i\rangle.
    $$
    For unambiguous discrimination, optimize over effects $E_i\succeq 0$ and an inconclusive effect $E_{?}\succeq 0$ satisfying $\sum_i E_i+E_{?}=I$. Require $\langle\psi_i,E_j\psi_i\rangle=0$ for every $i\ne j$. The failure probability is
    $$
    \frac1n\sum_i\langle\psi_i,E_{?}\psi_i\rangle
    =1-\frac1n\sum_i\langle\psi_i,E_i\psi_i\rangle.
    $$
    In each scheme the claimed optimum is attained by a measurement for $\phi$ and is compared with every normalized pure probe and every admissible global measurement for that probe.

## Source or original work

    Caitao Zhan, Himanshu Gupta, Mark Hillery. Optimizing Initial State of Detector Sensors in Quantum Sensor Networks. ACM Transactions on Quantum Computing, 2024. Section Eight, subsection One, item Two, page twenty, and Section Nine, final paragraph, page twenty-three.

## Definitions and assumptions

    Let $n\ge 3$. Exactly one of the $n$ qubit sensors fires, with prior probability $1/n$ for each sensor. The same single-qubit unitary $U$ acts on the firing sensor, with eigenvectors $u_+,u_-$ and eigenvalues $e^{i\theta},e^{-i\theta}$, respectively. For a normalized pure probe $\psi\in(\mathbb C^2)^{\otimes n}$, its final states are $\psi_i=U_i\psi$, where $U_i$ applies $U$ at sensor $i$ and the identity elsewhere.
    
    Write all angles in radians and set
    $$
    q=\left\lceil\frac n2\right\rceil,\qquad
    T=\frac12\arccos\!\left(-\frac{q-1}{q}\right),\qquad
    \theta\in(0,T]\cup[\pi-T,\pi).
    $$
    Index the tensor-product eigenbasis by words $x\in\{0,1\}^n$, taking $1$ to represent $u_+$. Let $S_k$ be the set of words of weight $k$. At two fixed distinct positions, let $R_k$ count the words in $S_k$ with equal bits and let $L_k$ count those with different bits. Set
    $$
    a_k(\theta)=\frac{R_k+\cos(2\theta)L_k}{R_k+L_k},
    \qquad 0\le k\le n.
    $$
