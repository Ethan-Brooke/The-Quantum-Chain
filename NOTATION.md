# Notation

One symbol, one meaning, across every page of the chain. Each symbol follows the convention of the field it comes from: lattice gauge theory for the world's links, quantum walks for its steps, operator algebras for the readout, and quantum information for the far end. Where two fields use the same letter, the table says which one we keep and what the other becomes. The last column gives the name in the Lean tree.

## The lattice and its gauge field

Convention: lattice gauge theory (Wilson; Kogut–Susskind).

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $x = (x_1,x_2,x_3) \in \mathbb Z^3$ | a site | lattice site | `p : V3` (a place) |
| $\mu,\nu \in \{1,2,3\}$ | axes | lattice directions | `k : Fin 3`, with $\mu = k+1$ |
| $\hat\mu$ | unit step along axis $\mu$ | lattice unit vector | `ahead k`, `behind k` |
| $n_\mu(x) \in \mathbb Z_4$ | the link from $x$ to $x+\hat\mu$ | integer gauge field | `L k x` (links) |
| $U_\mu(x) = i^{\,n_\mu(x)}$ | its phase | link variable, parallel transporter | `iPow (L k x)` |
| $A_\mu(x) = \tfrac{\pi}{2}\, n_\mu(x)$ | the same, as an angle | lattice gauge potential, $U = e^{iA}$ | |
| $F_{\mu\nu}(x) = n_\mu(x) + n_\nu(x+\hat\mu) - n_\mu(x+\hat\nu) - n_\nu(x)$ | the loop count of a square, mod 4 | plaquette field strength, lattice curl | `loopXY L x` |
| $U_{\mu\nu}(x) = i^{\,F_{\mu\nu}(x)}$ | the phase round that square | plaquette variable, Wilson loop | `qtC (loopXY L x)` |
| $\Phi$ | total $F$ through a set of plaquettes | magnetic flux; $\Phi = 1$ is a quarter flux quantum | `eastFlux`, … |
| $\Phi_{\mathrm e},\Phi_{\mathrm w},\Phi_{\mathrm n},\Phi_{\mathrm s}$ | flux through the two plaquettes on one side of a site | | `eastFlux L x`, … |
| $g(x) \in \mathbb Z_4$ | a turn at each site | gauge transformation: $n_\mu(x) \mapsto n_\mu(x) + g(x+\hat\mu) - g(x)$ | `linksTurned g L` |
| $\bar n = -n$ | every link reversed | complex conjugation of the field | `negL L` |

## The walk

Convention: discrete-time quantum walks (Aharonov–Davidovich–Zagury; Ambainis).

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $\psi(x) = \big(\psi_+(x),\, \psi_-(x)\big) \in \mathbb C^2$ | the field at a site: the part moving with the axis, and the part moving against it | two-component walker, chirality components | `toC (ψ x)` = (`a`, `b`) |
| $C = \begin{pmatrix} 1 & i \\ 1 & -i \end{pmatrix}$ | the relay | coin operator; $C = \sqrt2 \times$ unitary | `relay` |
| $S_\mu$ | move $\psi_+$ forward and $\psi_-$ back along $\mu$, through the links | conditional shift | `tickThrough` |
| $W_\mu = S_\mu C$ | one tick along $\mu$ | one step of the walk | `tick k` |
| $w = \mu_t \cdots \mu_1$ | a word of ticks, first applied on the right | a walk sequence | `List WorldStep` |
| $t$ | the number of ticks | time step | |

## Reading the walk at a site

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $r = (r_1, r_2) \in \mathbb C^2$ | what a word reads at a site, from a unit held in $\psi_+$ and in $\psi_-$ | amplitudes | `readRow` |
| $T$, with $T_{ij} = \overline{r_i}\, r_j$ | a site's table for a word | rank-one Hermitian matrix | `table` |
| $\Delta(T_1,T_2,T_3) = \operatorname{tr}(T_1T_2T_3)$ | the product of three tables, traced | Bargmann invariant | |
| $h = \operatorname{Im}\Delta$ | the hand | imaginary part of the Bargmann invariant; a geometric phase | `hand` |

## Scores and the readout algebra

Convention: general probabilistic theories for the score; operator algebras (GNS) for the readout.

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $V$, $V^{*}$ | the real spaces of preparation classes and of test classes | state space, effect space | `VP`, `VE` |
| $\langle e, s\rangle$ | the score of test $e$ on preparation $s$ | the pairing of effects with states | `C e s` |
| $\theta : V \to V^{*}$ | each preparation's own test | a duality map | `theta` |
| $g(s,t) = \tfrac12\big(\langle\theta s,t\rangle + \langle\theta t,s\rangle\big)$ | the ledger form | metric, real inner product | `ledgerForm` |
| $\omega(s,t) = \tfrac12\big(\langle\theta s,t\rangle - \langle\theta t,s\rangle\big)$ | the orientation form | symplectic form (as in a Kähler triple $g, J, \omega$) | `orientationForm` |
| $\mathcal W$ | the words of tests | free algebra | |
| $\mathcal N$ | the combinations no score sees | null ideal | `N` |
| $\mathcal A = \mathcal W/\mathcal N$ | the readout algebra | algebra of observables | the quotient |
| $a^{*}$ | the adjoint | involution, $*$-operation | `star` |
| $\mathcal Z(\mathcal A)$ | what commutes with all of $\mathcal A$ | centre | |
| $\varphi$, $\varphi_s$ | a positive unital linear functional; the one for state $s$ | state on an algebra | `ω s` |

## The knocks and the complex unit

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $Z$ | the knock: the occupant's own step of re-entry, $Z^4 = 1$ | $\mathbb Z_4$ clock operator | `knock` |
| $Z_x$ | the occupant's knock at one site | local phase rotation | `knockAt x` |
| $J$ | the common knock: a central element with $J^2 = -1$ | complex structure | `iTurn`, the common knock |
| $R_{\pi/2} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ | the modulator's step on its two outputs, $(u,v) \mapsto (-v,u)$ | rotation by a quarter turn | `quarterOn 3 7` |
| $\iota : \mathcal A \hookrightarrow \mathcal B$ | a one-to-one map of rings | faithful representation | |

## The far end

Convention: quantum information (Nielsen–Chuang; Watrous).

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $\rho$ | a state | density matrix, $\rho \ge 0$, $\operatorname{tr}\rho = 1$ | `ρ` |
| $E$, $\{E_k\}$ | an effect; a measurement's effects | effect, $0 \le E \le 1$; POVM, $\sum_k E_k = 1$ | `e`, `effectOf` |
| $\operatorname{tr}(\rho E)$ | the weight of an effect on a state | trace rule (Born form) | `weight_trace` |
| $\pi(E) \in M_n(\mathbb C)$ | an effect's matrix | representation | `e x` |
| $\mathcal E$ | a process | quantum channel | |
| $\{K_k\}$, $\sum_k K_k^{*}K_k = 1$ | its operators | Kraus operators | item (vi) |
| $\operatorname{Choi}(\mathcal E)$ | its matrix on a doubled system | Choi matrix | K5 |

## Cost

Convention: APF (Paper 1).

| Symbol | Meaning | Standard name | In Lean |
|---|---|---|---|
| $\kappa(x)$ | A2's price at a site: one record per odd plaquette, shared by its four corners | admissibility cost | `pricePerPlace` |
| $\varepsilon^{*}$ | the least cost of a support-novel record | marginal floor | |

## Letters we kept, and what gave way

| Letter | Kept for | Not used for, and what that became |
|---|---|---|
| $K$ | Kraus operators | the knock: now $Z$ |
| $C$ | the walk's coin | the Choi matrix: now $\operatorname{Choi}(\mathcal E)$ |
| $J$ | the complex structure | the Choi matrix (Watrous's $J(\Phi)$) |
| $\omega$ | the symplectic, orientation form | states on an algebra: now $\varphi$ |
| $\Phi$ | magnetic flux | quantum channels: now $\mathcal E$ |
| $\pi$ | representations, and the number $\pi$ | A2's price: now $\kappa$ |
| $Z$ | the clock operator $Z$ | the centre: now $\mathcal Z(\mathcal A)$ |
| $F$ | plaquette field strength | |
| $E$ | effects | the east side: now the subscript $\mathrm e$ |
