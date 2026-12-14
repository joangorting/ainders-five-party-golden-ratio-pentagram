# Five-Party Golden-Ratio Pentagram Law, Metric-Tree Blindness, and Free Semiring Generation in Tensor Restriction

**Ainders Math Lab (`ainders.dk`)**  
December 14, 2026  
Version `1.0.0` with Lean `v4.34.1` and exact arithmetic checks

---

## Abstract

Fix a field $k$ and an integer bond dimension $q\ge2$. Split the twelve undirected Hamiltonian cycles of $K_5$ into the two orbits of $A_5$. The coherent direct sums $S_q$ and $T_q$ each contain six cycle tensors, one per cycle in the corresponding orbit. Every summand uses five wires of exponent one, and every party has degree two in each summand. This pair requires no choice of weights.

1. **Grouping and metric trees (Theorems 1–2).** The two tensors have the same restriction class under all 51 non-discrete partitions, including all 10 single mergers and 15 bipartitions. For natural-coefficient polynomials $P,Q$, equality of the classes of $P(S_q,T_q)$ and $Q(S_q,T_q)$ after all such groupings is equivalent to equality after $01|23|4$ alone and to $P(Z,Z)=Q(Z,Z)$. For every tree metric, ultrametric or line placement, the maximum cycle lengths of the two parities agree.
2. **Exact two-sided golden-ratio limiting conversion rate (Theorem 3).** Over every field $k$, the ordinary exact restriction rates in both directions satisfy
   $$\lim_{q \to \infty} R_k(S_q \to T_q) \;=\; \lim_{q \to \infty} R_k(T_q \to S_q) \;=\; \frac{2 + \sqrt{5}}{5} \;=\; \frac{3\varphi + 2}{5\varphi} \;\approx\; 0.8472135955,$$
   with uniform logarithmic error bounds. A three-mode real Fourier sum of squares over $\mathbb Q(\sqrt5)$ gives the sharp comparison of cycle maxima from five cyclic instances each of the Berg–Nikolaev and Ptolemy inequalities. The limiting rate lies below $r_*\approx 0.8871777730$, the infimum in companion Paper 3, Theorem 8, for balanced four-party matching pairs with at least two occupied target columns. The comparison concerns different families.
3. **Free semiring generation and single-point simultaneous separation (Theorem 4).** For every fixed $q\ge2$, the joint spectral values of $S_q$ and $T_q$ satisfy no nonzero real polynomial identity. It follows that the pair **freely generates** a copy of $\mathbb{N}[X,Y]$ before grouping (`FiveProof.dense`, `FiveProof.free`). Moreover, by a Baire-category argument, there exists a **single** Strassen spectral point at which every nonzero rational polynomial evaluates nontrivially for every integer $q \ge 2$ (`FiveProof.one`).
4. **Strict finite-bond catalytic non-conversion at every $q \ge 2$ (Theorem 5).** Over every field $k$ and every integer $q \ge 2$, the operational rates satisfy $R_k(S_q \to T_q) = R_k(T_q \to S_q) < 1$ (`FiveProof.symmetric`, `FiveProof.strict`). For every $n \ge 1$, every common summand $D$, and every nonzero catalyst $C$, neither $(S_q^{\otimes n} \oplus D) \otimes C$ nor $(T_q^{\otimes n} \oplus D) \otimes C$ restricts to the other (`FiveProof.obstruction`).

The formalization includes 19 core Lean modules and a plane closure module. With `--plane` it reports 87 axiom checks. Section 5 identifies the precise statements checked by Lean and the independent Python tests.

---

## 1. Construction and Symmetry

Fix a field $k$, five labeled parties $\{0, 1, 2, 3, 4\}$ (`Fin 5`), and an integer bond dimension $q \ge 2$. For an undirected Hamiltonian $5$-cycle $C$ on $K_5$ with edge set $E(C)$ ($|E(C)| = 5$), let $E_{ij}(q)$ denote the wire $\sum_{a=1}^q e_a\otimes e_a$ on legs $i,j$ with unit factors elsewhere. Define
$$M_q(C) := \bigotimes_{\{i,j\} \in E(C)} E_{ij}(q).$$
The complete graph $K_5$ contains $\frac{4!}{2} = 12$ distinct undirected Hamiltonian $5$-cycles. Because the automorphism group $\mathrm{Aut}(C_5) = D_5$ consists solely of even permutations (every nonidentity rotation is a $5$-cycle and every reflection is a product of two disjoint transpositions, so $D_5 \subset A_5$), the $12$ Hamiltonian $5$-cycles split into two $A_5$-orbits of size $6$. Let $\mathcal E$ be the orbit of $(0,1,2,3,4)$ and $\mathcal O$ the orbit of $(0,1,2,4,3)$. The names *even* and *odd* refer to the parity of the relabeling from the first tour.

Any odd permutation $\tau \in S_5 \setminus A_5$ — in particular, any single transposition $(a\; b)$ — maps $\mathcal{E}$ bijectively onto $\mathcal{O}$ and $\mathcal{O}$ bijectively onto $\mathcal{E}$ (`PentagramOAI.even_odd_disjoint`, `swap_maps_even_to_odd`, `swap_maps_odd_to_even`, `FiveProof.swap`). The two coherent direct sums are
$$S_q := \bigoplus_{C \in \mathcal{E}} M_q(C), \qquad T_q := \bigoplus_{C \in \mathcal{O}} M_q(C).$$

For any five-point symmetric distance function $d : \mathrm{Fin}\,5 \times \mathrm{Fin}\,5 \to \mathbb{R}_{\ge 0}$, define the peak cycle lengths
$$L_{\mathrm{even}}(d) := \max_{C \in \mathcal{E}} \sum_{e \in E(C)} d(e), \qquad L_{\mathrm{odd}}(d) := \max_{C \in \mathcal{O}} \sum_{e \in E(C)} d(e).$$

Write $A\ge B$ if local linear maps take $A$ to $B$ and $A\sim B$ for mutual restriction. Grouping combines all legs of each block into one party. For the tensors considered here, the ordinary exact restriction rate (`ExactRate.rate`) is
$$R_k(A\to B)=\sup\{m/n : n,m\in\mathbb N,\ n>0,\ A^{\otimes n}\ge B^{\otimes m}\}.$$
A Strassen spectral point $F$ is normalized, nonnegative, additive under direct sum, multiplicative under tensor product and monotone under restriction. Its wire pseudometric $d_F$ satisfies $F(E_{ij}(q))=q^{d_F(i,j)}$ for $i\ne j$. Thus $F(S_q)$ and $F(T_q)$ are sums of the six powers $q^{\mathrm{len}_{d_F}(C)}$ of their respective parities (`FiveProof.values`).

The 52 set partitions have $1,15,25,10,1$ possibilities with one through five blocks, respectively. A proper grouping here means a non-discrete partition, equivalently a surjection identifying at least two parties, up to renaming blocks. This includes the 50 groupings with two to four blocks and the one-block grouping.

---

## 2. Complete Grouping Blindness and Metric-Tree Blindness

### Theorem 1 (Exact Grouping Collapse, unconditional in Lean `v4.34.1`, `CycleForms.lean`, `ClassEval.lean`, `DiagonalLaw.lean`)
*Fix any field $k$ and integer $q \ge 2$.*
1. *For every proper grouping, $S_q$ and $T_q$ have the same grouped restriction class (`FiveProof.merge`). Separately, if a five-party spectral point has $d_F(a,b)=0$ for some $a\ne b$, then $F(S_q)=F(T_q)$ and its logarithmic price ratio is one (`PentagramOperationalRate.pentagram_two_party_merger_blind`).*
2. *For any two natural-coefficient polynomials $P, Q \in \mathbb{N}[X, Y]$ (evaluated via $\oplus$ and $\otimes$ in the restriction semiring), the following conditions are equivalent (`FiveProof.three` and `FiveProof.quotient`).*
   - *(a) $P(S_q, T_q)$ and $Q(S_q, T_q)$ are mutually restricting after every proper grouping.*
   - *(b) $P(S_q, T_q)$ and $Q(S_q, T_q)$ are mutually restricting after the single three-block grouping $01|23|4$.*
   - *(c) $P(Z, Z) = Q(Z, Z)$ as formal univariate polynomials.*

*Proof sketch.* Any proper partition puts two distinct parties $a,b$ in the same block. Transposing them exchanges the two cycle families while preserving every projected edge multiset, so the grouped classes agree (`FiveProof.merge`). The grouping map is a semiring homomorphism on classes. Thus (c) implies (a) by collecting coefficients of equal total degree, and (a) implies (b). For the separate spectral statement, zero distance makes the two rows of $d_F$ equal by the triangle inequality. The same transposition then preserves all cycle lengths.

For (b) implying (c), start with the flattening point of block $01$ in $01|23|4$ and interpolate toward singleton $4$ using `AnchorProof.interpolate`. Three cycles in each parity cross the first cut twice, three cross it four times, and all cross the singleton cut twice. The common spectral value is
$$z(t) = 3q^2 + 3q^{4 - 2t} \qquad (0 \le t \le 1).$$
Since $z(t)$ is strictly decreasing for $q \ge 2$, equality of grouped classes forces $P(z(t), z(t)) = Q(z(t), z(t))$ on an infinite set, hence $P(Z, Z) = Q(Z, Z)$ (`FiveProof.three`, `FiveProof.quotient`). $\square$

### Theorem 2 (Complete Buneman Tree, Ultrametric, and Line Blindness, unconditional in Lean `v4.34.1`, `PentagramTreeBlindness.lean`, `PentagramGeometry.lean`)
*Let $d$ be a symmetric real array on $\mathrm{Fin}\,5$ satisfying Buneman's four-point condition for all $a,b,c,e\in\mathrm{Fin}\,5$, namely*
$$d(a,b) + d(c,e) \;\le\; \max\bigl(d(a,c) + d(b,e),\; d(a,e) + d(b,c)\bigr).$$
*Then the two peaks agree,*
$$L_{\mathrm{even}}(d)=L_{\mathrm{odd}}(d).$$
This is `pentagram_buneman_tree_blind`. The peak definitions extend to symmetric real arrays. For **metrics**, Buneman's condition is equivalent to isometric embedding into a weighted tree with possible Steiner vertices. For pseudometrics one can first identify labels at distance zero. The result includes every ultrametric (`pentagram_ultrametric_blind`), every real-line placement $d(i,j)=|x_i-x_j|$ (`pentagram_line_metric_blind`), and every spectral wire pseudometric satisfying the condition (`pentagram_spectralPoint_tree_blind`). This assertion concerns maxima of lengths.

*Proof (`pentagram_five_line_buneman_dominance`).* Take a cycle $C=(v_0,v_1,v_2,v_3,v_4)$ of either parity. For each $i\in\mathbb Z/5\mathbb Z$, apply the four-point condition to consecutive vertices to obtain
$$d(v_i, v_{i+1}) + d(v_{i+2}, v_{i+3}) \;\le\; \max\bigl(d(v_i, v_{i+2}) + d(v_{i+1}, v_{i+3}),\; d(v_i, v_{i+3}) + d(v_{i+1}, v_{i+2})\bigr).$$
- If the **first** term in the maximum dominates the left side for some $i$, swap $v_{i+1}$ and $v_{i+2}$. The middle edge is reversed and has unchanged length by symmetry. The two other affected edges have total length equal to that first term. The new cycle has opposite parity and length at least $\mathrm{len}(C)$.
- Otherwise, the **second** term dominates for every $i$. Sum the five inequalities. The terms $d(v_i,v_{i+3})$ run through the five diagonals, and the terms $d(v_{i+1},v_{i+2})$ run through the sides. Thus
  $$2\,\mathrm{len}(C)\le \mathrm{len}(C^*)+\mathrm{len}(C),$$
  where $C^*=(v_0,v_2,v_4,v_1,v_3)$. The index permutation $(1\;2\;4\;3)$ is odd, so $C^*$ has opposite parity and length at least $\mathrm{len}(C)$.

Applying this argument to a maximizer of each parity proves the equality. $\square$

---

## 3. The Exact Golden-Ratio Law and Three-Mode $\mathbb{Q}(\sqrt{5})$ Sum-of-Squares Proof

Let $\varphi := \frac{1 + \sqrt{5}}{2}$ be the golden ratio and set
$$r_{\mathrm{gold}} := \frac{2 + \sqrt{5}}{5} = \frac{3\varphi + 2}{5\varphi} \approx 0.8472135954999579$$

### Theorem 3 (Exact Two-Sided Limiting Conversion Rate, `PentagramSOS.lean`, `BergNikolaev.lean`, `PentagramOAIBridge.lean`, `PentagramGeometry.lean`, `PentagramOperational.lean`, `PentagramOperationalRate.lean`)
*Fix an arbitrary field $k$.*
1. *(Unconditional spectral lower bound and regular-pentagon rigidity)* *For every Strassen spectral point $F$ on $\mathrm{Fin}\,5$ over $k$,*
   $$r_{\mathrm{gold}}\,L_{\mathrm{odd}}(d_F) \;\le\; L_{\mathrm{even}}(d_F) \qquad \text{and} \qquad r_{\mathrm{gold}}\,L_{\mathrm{even}}(d_F) \;\le\; L_{\mathrm{odd}}(d_F)$$
   *(`pentagram_oai_golden_floor`, `pentagram_oai_golden_floor_rev`, `pentagram_spectral_lower_fwd`, `pentagram_spectral_lower_rev`). More generally, the inequalities hold for five labeled points in a $\mathrm{CAT}(0)$ space. For a nonzero distance array, equality in the first inequality occurs precisely when an odd maximizing cycle is the pentagram of a regular pentagon up to scale, as a distance array. For the second inequality exchange the parities.*
2. *(Unconditional finite-$q$ operational lower windows)* *For every field $k$ and every integer $q \ge 2$,*
   $$R_k(S_q \to T_q) \;\ge\; r_{\mathrm{gold}} - \frac{4}{5}\,r_{\mathrm{gold}}\,\frac{\log 6}{\log q}, \qquad R_k(T_q \to S_q) \;\ge\; r_{\mathrm{gold}} - \frac{4}{5}\,r_{\mathrm{gold}}\,\frac{\log 6}{\log q}$$
   *(`PentagramOperationalRate.pentagram_operational_lower_window`). The separate proofs in `PentagramOperational.pentagram_operational_lower` and `pentagram_operational_lower_rev` use the larger error $2\log 6/\log q$.*
3. *(Regular-pentagon upper windows and exact limit)* *For every integer $q\ge2$, the plane theorem `OAI.Hierarchy.HasSpectralFlat.plane k` supplies the hypothesis of `PentagramOperationalRate.pentagram_regular_upper_window`, giving*
   $$R_k(S_q \to T_q) \;\le\; r_{\mathrm{gold}} + \frac{4}{5}\,\frac{\log 6}{\log q}, \qquad R_k(T_q \to S_q) \;\le\; r_{\mathrm{gold}} + \frac{4}{5}\,\frac{\log 6}{\log q},$$
   *and therefore*
   $$\lim_{q \to \infty} R_k(S_q \to T_q) \;=\; \lim_{q \to \infty} R_k(T_q \to S_q) \;=\; \frac{2 + \sqrt{5}}{5}$$
   *(`Paper4Closed.closed_pentagram_two_sided_limit`). The separate forward proof `Paper4Closed.closed_pentagram_exact_limit` uses the upper error $2\log 6/\log q$.*

### The Three-Mode Real-Fourier $\mathbb{Q}(\sqrt{5})$ Sum-of-Squares Proof (`PentagramSOS.lean`, `BergNikolaev.lean`)
Take five labeled points in a $\mathrm{CAT}(0)$ space, allowing coincidences. This covers $d_F$ by `OAI.Computability.VPVNP.WireTensor.SpectralPoint.catZero_embedding`. Label the points $p_0,\dots,p_4$ so that a maximizing odd cycle is $(p_0,p_2,p_4,p_1,p_3)$. This relabeling preserves parity because the index permutation $i\mapsto 2i$ is odd. With indices modulo five, put
$$x_i=d(p_i,p_{i+1}),\qquad u_i=x_{i+3},\qquad y_i=d(p_i,p_{i+2}),\qquad Y=\sum_i y_i=L_{\mathrm{odd}}.$$
The even lengths are $\sum_i u_i$ and the five values
$$E_i=u_{i-1}+u_{i+1}+y_{i-1}+y_i+y_{i+1}$$
from `PentagramC5.evenCycle`. Write $M=L_{\mathrm{even}}$.

On each consecutive quadruple the Berg–Nikolaev inequality in its quasilinear form and Ptolemy's inequality give
$$\begin{aligned}
B_i&=x_i^2+x_{i+2}^2+2x_{i+1}y_{i+3}-y_i^2-y_{i+1}^2\ge0,\\
P_i&=x_i x_{i+2}+x_{i+1}y_{i+3}-y_i y_{i+1}\ge0 .
\end{aligned}$$
The first uses `PentagramC5.berg_nikolaev_of_catZero` with points ordered $i,i+3,i+2,i+1$, or directly `PentagramOperationalRate.berg_nikolaev_of_hasCATZeroSegments`. The second uses `PentagramC5.ptolemy_of_catZero`. Hence
$$Q_i=B_i+2P_i=(u_{i+2}+u_{i+4})^2+4u_{i+3}y_{i+3}-(y_i+y_{i+1})^2\ge0.$$
Set $s=\sqrt5$ and
$$W_i=(3-s)u_i+\varphi(u_{i-1}+u_{i+1})+y_{i-1}+y_{i+1}.$$
Every $W_i$ is nonnegative, and $\sum_i W_i=4\sum_i u_i+2Y$ is positive unless all distances vanish. The exact identity `PentagramC5.pentagram_sos_identity` rearranges to
$$\left(\sum_i W_i\right)(M-r_{\mathrm{gold}}Y)
=\sum_i W_i(M-E_i)+\sum_i Q_i+\mathcal S(u,y).$$

For completeness, write $S_0(v)=\sum_i v_i$, $C_j(v)=\sum_i v_i\cos(2\pi ji/5)$ and $S_j(v)=\sum_i v_i\sin(2\pi ji/5)/\sin(2\pi j/5)$ for $j=1,2$. These normalized forms have coefficients in $\mathbb Q(\sqrt5)$. Define
$$\begin{aligned}
q_0(U,V)&=4(U-(s-1)V/2)^2,\\
q_1(U,V)&=3(s-2)(U-(s+1)V/6)^2+(8+s)V^2/3,\\
q_2(U,V)&=(3-s)(U-(s-1)V/4)^2/2+(13-s)V^2/8.
\end{aligned}$$
Using $q_j[D]=q_j(D(u),D(y))$, the weighted sum of nine squares is
$$\mathcal S=\tfrac15q_0[S_0]+\tfrac25q_1[C_1]+\tfrac{5+s}{20}q_1[S_1]
+\tfrac25q_2[C_2]+\tfrac{5-s}{20}q_2[S_2].$$
Expansion using $s^2=5$ verifies the identity. All coefficients of squares are positive. Thus $M\ge r_{\mathrm{gold}}Y$, including the trivial all-zero case. At equality $\mathcal S=0$. Both nonconstant frequencies vanish in both arrays, and the constant mode gives $u_i=u$, $y_i=\varphi u$ (`PentagramC5.pentagram_rigidity`). Conversely, these distances give $Y=5\varphi u$ and $M=(2+3\varphi)u$ (`pentagram_regular_ratio`). An odd relabeling gives the reverse bound and its equality case.

For an explicit realization, `PentagramGeometry.pentPt` has side $2$ and diagonal $2\varphi$, giving peaks $6\varphi+4$ and $10\varphi$. The second construction, `PentagramOperationalRate.pentagonVerts`, has side $\sqrt{(5-\sqrt5)/2}$ and the same diagonal-to-side ratio. The plane theorem and `RectangleSite.normalized_distances` realize these distances up to a common positive factor. Both orientations are available (`regular_pentagon_spectral_points`).

### From peaks to exact restriction rates

Each tensor restricts to the size-two diagonal by keeping two summands and restricting each to a unit. Consequently its spectral values exceed one, and `ExactRate.prop_5_2` in `lean/deps/Rate.lean` gives
$$R_k(A\to B)=\min_F\frac{\log F(A)}{\log F(B)}$$
for either ordering of the pair. For each $F$ let $a,b$ be the corresponding peaks. Summing the five spanning-star bounds $\sum_j d_F(i,j)\ge1$ gives total unordered edge length at least $5/2$. Each edge occurs three times per parity, so both averages, and hence both maxima, are at least $5/4$ (`five_div_four_le_peaks`).

Put $\delta=\log 6/\log q$. The normalized values $\log F(A)/\log q$ and $\log F(B)/\log q$ lie in $[a,a+\delta]$ and $[b,b+\delta]$. For every $F$, their ratio is at least $a/(b+\delta)\ge r_{\mathrm{gold}}(1-\delta/b)$. At the regular spectral placement with $a=r_{\mathrm{gold}}b$ the ratio is at most $(a+\delta)/b=r_{\mathrm{gold}}+\delta/b$. Taking the minimum proves the claimed windows. Letting $q\to\infty$ proves the limits. $\square$

---

## 4. Free Semiring Generation and Strict Finite-Bond Catalytic Separation

### Theorem 4 (Free Generation of $\mathbb{N}[X, Y]$ and Simultaneous Baire Separator, `FiveSites.lean`, `Independence.lean`, `Waves.lean`, `TraceCurve.lean`, `ClassEval.lean`, `Generic.lean`)
*Fix any field $k$. The plane input below is supplied by `OAI.Hierarchy.HasSpectralFlat.plane k`.*
1. *(Algebraic independence at every $q \ge 2$, `FiveProof.dense`, `FiveProof.free`)* *For every integer $q \ge 2$, the joint spectral evaluations $(F(S_q), F(T_q))$ over all five-party Strassen spectral points satisfy **no nonzero real polynomial identity**. In particular, for any two polynomials $P, Q \in \mathbb{N}[X, Y]$, $P(S_q, T_q)$ and $Q(S_q, T_q)$ are mutually restricting if and only if $P = Q$ identically — $(S_q, T_q)$ freely generate $\mathbb{N}[X, Y]$.*
2. *(Single-point simultaneous separator, `FiveProof.one`)* *For any prescribed countable set $C\subseteq\mathbb R$ (in particular $C=\mathbb Q$), there is a **single** Strassen spectral point $F$ over $k$ such that for **every** integer $q\ge2$ and every nonzero polynomial $P$ with coefficients in $C$, one has $P(F(S_q),F(T_q))\ne0$.*

*Proof sketch.* Place the five parties at $(0,0),(4,0),(9,0),(9,12),(0,12)$ (`FiveSites.lean`). The second point lies on the bottom side of the rectangle. The convex hull is unchanged, so the planar diagonal price is $9+12=21$ by additivity on the two generating segments (`FiveProof.width`). Interpolating a fraction $t\in[0,1]$ toward singleton $0$ via `AnchorProof.interpolate` gives every cycle of Euclidean length $L$ the value
$$q^{(1-t)L/21+2t}=q^2\exp((L-42)x),\qquad x=(1-t)\log(q)/21.$$
Writing $h=\sqrt{160}$, the six offsets $L-42$ in the order of `FiveGoal.lean` are
$$\begin{aligned}
X(q,x)&:\quad 0,\ 4+h,\ 8,\ 18,\ 4+h,\ -4+h,\\
Y(q,x)&:\quad 10+h,\ 14,\ 6,\ 2+h,\ -8+h,\ 6.
\end{aligned}$$
Since $12<h<13$, the exponential sums have unique leading exponents $18$ and $10+h$ (`Waves.lean`). By irrationality of $h$, the quantities $18i+(10+\sqrt{160})j$ are pairwise distinct for $(i,j)\in\mathbb N^2$. A real polynomial relation on $[0,\log(q)/21]$ extends by analyticity to all real $x$. If the polynomial is nonzero, let $M$ be the largest weight among terms of nonzero coefficient. Divide by $e^{Mx}$ and send $x$ to infinity. Only the leading coefficient times $q^{2(i+j)}$ remains, a contradiction (`FiveProof.no_relation` and `FiveProof.dense`). Equality of restriction classes forces equality under all spectral evaluations, which gives freeness by subtraction.

For each nonzero polynomial with coefficients in the prescribed countable set and each $q\ge2$, the nonvanishing parameters $s=1-t$ form an open dense set. Baire's theorem gives a common $s\in(0,1)$ for these countably many tests. Interpolate once at $t=1-s$ to obtain the same point for all $q$ (`FiveProof.one`). The polynomials are evaluated at one bond dimension at a time. $\square$

### Theorem 5 (Strict Finite-Bond Catalytic Non-Conversion for Every $q \ge 2$, `Separate.lean`)
*Fix a field $k$ and an integer $q\ge2$.*
1. *(Exact rate symmetry & strict sub-unity, `FiveProof.symmetric`, `FiveProof.strict`)*
   $$R_k(S_q \to T_q) \;=\; R_k(T_q \to S_q) \;<\; 1.$$
2. *(Catalytic & common-summand non-conversion, `FiveProof.obstruction`)* *For every integer $n \ge 1$, every five-party tensor $D$ (common summand), and every nonzero five-party tensor $C$ (catalyst),*
   $$(S_q^{\otimes n} \oplus D) \otimes C \;\not\ge\; (T_q^{\otimes n} \oplus D) \otimes C \qquad \text{and} \qquad (T_q^{\otimes n} \oplus D) \otimes C \;\not\ge\; (S_q^{\otimes n} \oplus D) \otimes C.$$

*Proof.* The transposition $(0\;1)$ exchanges the two spectral values (`FiveProof.exchange`). Thus the two sets of logarithmic ratios are identical and so are their minima (`FiveProof.symmetric`). Theorem 4 applied to $X-Y$ gives a point where the values differ. After a possible transposition we have $1<F(S_q)<F(T_q)$, so the forward rate is strictly below one, as is the reverse rate. Every nonzero tensor $C$ restricts to the unit by selecting a nonzero coefficient and rescaling. Hence $F(C)\ge1$. Raising the strict inequality to the power $n>0$, adding $F(D)$ and multiplying by $F(C)$ preserves strict order, contradicting monotonicity of any proposed forward restriction. Use the transposed point for the reverse direction. $\square$

---

## 5. Formal Verification Inventory and Evidence Boundary

The 19 core Lean modules print **83 selected axiom receipts**. With `--plane`, the 20th module adds three local theorems and one check of the imported plane theorem, giving **87 distinct receipts**. This counts `#print axioms` outputs, excluding the separate logs of the 28 vendored dependencies. The build uses Lean `v4.34.1` and `-DwarningAsError=true`. In the full run 86 receipts report exactly `propext`, `Classical.choice` and `Quot.sound`. Only `FiveProof.proper` reports `propext` alone.

| Component | Modules (`lean/`) | Receipts | Status |
|---|---|---:|---|
| **Fourier SOS and CAT(0) bridge** | `PentagramSOS`, `BergNikolaev`, `PentagramOAIBridge`, `PentagramGeometry`, `PentagramOperational` | 21 | 19 without a plane premise, 2 with it (forward upper bound and limit) |
| **Tree blindness and rates** | `PentagramTreeBlindness`, `PentagramOperationalRate` | 15 | 13 without a plane premise, 2 with it (two-sided upper window and limit) |
| **Grouping, freeness and catalysts** | `FiveGoal`, `AlgebraGoal`, `OneGoal`, `CycleForms`, `FiveSites`, `Independence`, `Waves`, `TraceCurve`, `Separate`, `ClassEval`, `DiagonalLaw`, `Generic` | 47 | 42 without a plane premise, 5 with it (`realize`, `dense`, `free`, `one`, `strict`) |
| **Plane closure** | `UnconditionalClose` | 4 | Imported `plane`, forward limit, two-sided limit, and the conjunction of `Dense`, `Strict`, `Free` and `OnePoint` |

`UnconditionalClose.lean` applies the plane theorem over arbitrary fields. The upper-window lemmas remain parameterized and can be specialized by that same term. The SOS identity and the zero-SOS rigidity implication are separate Lean statements. Section 3 combines these with the regular example for the equality characterization. The tree proof starts from the four-point condition. The tree representation theorem is a literature input for its geometric interpretation.

`python/verify_pentagram_c5.py` checks the kernel and the nine positive leading principal minors after deleting the $u_0$ row and column of the SOS matrix. `python/verify_semiring.py` checks the cycle tables, all partitions and the exponents. For the six monomials of total degree at most two with coefficients in $\{0,1,2\}$ it finds 729 distinct formal graph sums and 105 projections under $01|23|4$. The general restriction-class conclusions follow from the Lean proofs.

### Positioning
The spectral geometry and plane inputs come from [OpenAI's Lean library at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI), specifically [`WireCATZero.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/VPVNP/WireCATZero.lean) and [`Flat.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Hierarchy/Flat.lean). Companion Papers 1 and 3 supply the local rate, placement and singleton interpolation arguments included in `lean/deps/`.

- [Berg and Nikolaev (2008)](https://doi.org/10.1007/s10711-008-9243-3), *Geometriae Dedicata* **133**, 195–218, characterize geodesic CAT(0) spaces by quadrilateral comparisons. Section 3 uses the quasilinear Cauchy–Schwarz inequality.
- [Toyoda (2020)](https://doi.org/10.1515/agms-2020-0111), *Analysis and Geometry in Metric Spaces* **8**(1), 114–165 ([arXiv:1907.09074](https://arxiv.org/abs/1907.09074)), characterizes CAT(0) **embeddability** for metrics on at most five points by the full family of weighted four-point $\boxtimes$ inequalities. We use five cyclic pairs of inequalities to compare two particular maxima on such configurations. We do not require a converse embedding theorem.
- [Buneman (1971)](https://www.research.ed.ac.uk/en/publications/the-recovery-of-trees-from-measures-of-dissimilarity/), *The Recovery of Trees from Measures of Dissimilarity*, Edinburgh University Press, pp. 387–395, supplies the tree-metric criterion used in Section 2.
