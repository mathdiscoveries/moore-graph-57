# Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57

## Open Problem and Core Definitions

**Open Problem (Hoffman and Singleton, 1960):** "Does there exist a diameter-2 Moore graph of degree $57$ (equivalently, a strongly regular graph $\operatorname{srg}(3250, 57, 0, 1)$)?" Existence of $\Gamma$ remains open; none of the results below construct or refute $\Gamma$.

- **Moore graph predicate (`IsMooreGraph G k`):** A finite simple $k$-regular graph $G$ on a nonempty finite vertex set $V$ in which every adjacent pair has $0$ common neighbors (triangle-free) and every distinct non-adjacent pair has $1$ common neighbor ($C_4$-free). Then $|V| = k^2 + 1$; for $k \ge 2$ this is a finite diameter-2 Moore graph $\operatorname{srg}(k^2 + 1, k, 0, 1)$, while $k = 0$ and $k = 1$ also admit $K_1$ (diameter $0$) and $K_2$ (diameter $1$).
- **Degree-57 Moore graph (`IsMoore57 G`):** Specialization to $k = 57$ ($\operatorname{srg}(3250, 57, 0, 1)$).
- **Spectral matrices:** Let $A$ be the rational adjacency matrix and $J$ the all-ones matrix on $V$. At $k = 57$, define $N_7 = 400 I + 50 A - J$, $N_{-8} = 455 I - 65 A + J$, $E_{57} = \frac{1}{3250} J$, $E_7 = \frac{1}{750} N_7$, and $E_{-8} = \frac{1}{975} N_{-8}$. A rational matrix $M \in M_V(\mathbb{Q})$ is $\mathbb{Z}_p$-integral if $p$ divides no reduced entry denominator of $M$.
- **Automorphisms and subconstituents:** For $g \in \operatorname{Aut}(G)$, let $(P_g)_{u, v} = \delta_{g(u), v}$ (and $P_\sigma$ for any permutation $\sigma$ of $V$), $\operatorname{Fix}(g) = \{v \in V : g(v) = v\}$, $a_0(g) = |\operatorname{Fix}(g)|$, $S_k(g) = \{v \in V : v \sim g^k(v)\}$, and $a_1(g) = |S_1(g)|$. For an edge $u \sim v$, set $F_u = N(u) \setminus \{v\}$, $F_v = N(v) \setminus \{u\}$, and $R_{uv} = \{w \in V : w \neq u,\, w \neq v,\, u \nsim w,\, v \nsim w\}$. For a vertex $v_0$, set $\Gamma_2(v_0) = (\{v_0\} \cup N(v_0))^c$. For $S, T \subseteq V$, set $e(S, T) = \sum_{u \in S} |N(u) \cap T|$. A subset $C \subseteq V$ is a coclique (independent set) if no two vertices of $C$ are adjacent.
- **Regular-subgraph bound profile (`nPSD`):** Define $n_{\mathrm{PSD}}(r) = 400 + 50 r$ for $r \le 49$, and $(n_{\mathrm{PSD}}(50), \dots, n_{\mathrm{PSD}}(56)) = (2894, 2940, 2987, 3036, 3087, 3138, 3193)$ (with $n_{\mathrm{PSD}}(r) = 3193$ for $r \ge 56$).
- **Depth-2 matching systems and wreath products:** A normalized depth-2 matching system of order $q$ (`Depth2MatchingSystem q`) is a family $P : \operatorname{Fin} q \times \operatorname{Fin} q \to S_q$ satisfying $P_{x, x} = 1$, $P_{y, x} = P_{x, y}^{-1}$, bijectivity of $y \mapsto P_{x, y}(a)$ for all $x, a$, $P_{y, z}(P_{x, y}(a)) \notin \{a, P_{x, z}(a)\}$ for pairwise distinct $x, y, z$ and all $a$, and injectivity of $y \mapsto P_{y, z}(P_{x, y}(a))$ on $\operatorname{Fin} q \setminus \{x, z\}$ for all $x \neq z$ and all $a$. A map $\operatorname{block} : \operatorname{Fin} q \to G$ to a finite group $G$ is a balanced block partition of block size $r$ if $|\operatorname{block}^{-1}(h)| = r$ for all $h \in G$. A permutation $\sigma \in S_q$ lies in the imprimitive wreath product $S_r \wr G$ (regular right-translation quotient) if $\exists g \in G$ with $\operatorname{block}(\sigma(a)) = \operatorname{block}(a) g$ for all $a \in \operatorname{Fin} q$.
- **Symmetric derangement families and gauge action:** A family $P : \operatorname{Fin} q \times \operatorname{Fin} q \to S_q$ is a symmetric derangement family if $P_{x, x} = 1$, $P_{y, x} = P_{x, y}^{-1}$, and $P_{x, y}(a) \neq a$ for all $x \neq y$ and $a$. The gauge group $S_q \times S_q$ acts by $((\pi, \tau) \cdot P)_{x, y} = \tau P_{\pi^{-1}(x), \pi^{-1}(y)} \tau^{-1}$.
- **Named Petersen graph (`petersenGraph`):** The simple graph on $\operatorname{Fin} 10$ with outer $5$-cycle $0\text{--}1\text{--}2\text{--}3\text{--}4\text{--}0$, inner pentagram $5\text{--}7\text{--}9\text{--}6\text{--}8\text{--}5$, and spokes $i\text{--}(i+5)$ for $i < 5$.

---

## Unconditional Results

1. **Hoffman–Singleton Degree Theorem (Hoffman and Singleton, 1960):** Every finite diameter-2 Moore graph $H$ of degree $d \ge 2$ satisfies $d \in \{2, 3, 7, 57\}$.

2. **Depth-2 Matching System Extraction:** For every finite graph $G$ satisfying `IsMooreGraph G k` (a diameter-2 Moore graph for $k \ge 2$, and also $K_2$ at $k = 1$ with $\operatorname{Fin} 0$) and every edge $v_0 \sim v_1$, there exist bijections $e_Q : \operatorname{Fin}(k - 1) \xrightarrow{\sim} N(v_0) \setminus \{v_1\}$ and $e_{F_1} : \operatorname{Fin}(k - 1) \xrightarrow{\sim} N(v_1) \setminus \{v_0\}$, a coordinate map $\operatorname{coord} : \operatorname{Fin}(k - 1)^2 \to V$ with $e_Q(x) \sim \operatorname{coord}(x, a) \sim e_{F_1}(a)$, and a normalized depth-2 matching system $M$ of order $k - 1$ such that $\operatorname{coord}(x, a) \sim \operatorname{coord}(y, b) \iff M.P_{x, y}(a) = b$ for all $x \neq y$ and $a, b$.

3. **Petersen $p = 3, 5$ Brauer Failure Counterexamples (existential and named forms):** Both existentially for some degree-3 Moore graph on $\operatorname{Fin} 10$ and explicitly for `petersenGraph`, `IsMooreGraph G 3` holds and $G$ admits:
   - an automorphism $g_3$ of exact order $3$ whose spectral idempotent $E_1 = \frac{1}{6}(4I + 2A - J)$ satisfies $E_1^2 = E_1$, $E_1$ is not $\mathbb{Z}_3$-integral, $a_0(g_3) = 1$, $a_1(g_3) = 0$, and $\operatorname{tr}(P_{g_3} E_1) = -1$;
   - an automorphism $g_5$ of exact order $5$ whose spectral idempotent $E_{-2} = \frac{1}{15}(5I - 5A + J)$ satisfies $E_{-2}^2 = E_{-2}$, $E_{-2}$ is not $\mathbb{Z}_5$-integral, $a_0(g_5) = 0$, $a_1(g_5) = 5$, and $\operatorname{tr}(P_{g_5} E_{-2}) = -1$.

4. **Prime-Order Brauer Trace–Rank Theorem (Ishida, 2026):** Let $p$ be a prime, $V$ a finite set, $\sigma \in \operatorname{Perm}(V)$ with $\sigma^p = 1$, $E \in M_V(\mathbb{Q})$ an idempotent ($E^2 = E$) commuting with $\sigma$ ($E_{\sigma(u), \sigma(v)} = E_{u, v}$), $D \in \mathbb{N}$ with $D > 0$ and $p \nmid D$, and $N \in M_V(\mathbb{Z})$ with $D E = N$. Then
   $$\operatorname{tr}(P_\sigma E) = \operatorname{rank}_{\mathbb{F}_p}\!\bigl(N|_{\operatorname{Fix}(\sigma) \times \operatorname{Fix}(\sigma)} \bmod p\bigr).$$

5. **Strict $2$-Regularity of Displacement Sets ($C_4$-Isolation):** In any finite graph $G$ satisfying `IsMooreGraph G d` (diameter-2 Moore graphs for $d \ge 2$, plus $K_1, K_2$ for $d < 2$), for any $g \in \operatorname{Aut}(G)$ and $k \in \mathbb{N}$ such that $g^{2k}(u) \neq u$ for every $u \in S_k(g)$, every vertex $u \in S_k(g)$ has exact degree $2$ inside $S_k(g)$.

6. **Frobenius $F_{21}, F_{39}, F_{55}, F_{57}$ Displacement–Fixed Disjointness:** In any finite graph $G$ satisfying `IsMooreGraph G d` (diameter-2 Moore graphs for $d \ge 2$, plus $K_1, K_2$ for $d < 2$), for any $x, y \in \operatorname{Aut}(G)$ satisfying $x^p = 1$ and $y x y^{-1} = x^r$ with $(p, r \bmod p)$ in
   - $p = 7,\; r \bmod 7 \in \{2, 4\}$ ($F_{21}$),
   - $p = 13,\; r \bmod 13 \in \{3, 9\}$ ($F_{39}$),
   - $p = 19,\; r \bmod 19 \in \{7, 11\}$ ($F_{57}$), or
   - $p = 11,\; r \bmod 11 \in \{3, 4, 5, 9\}$ ($F_{55}$),
   $\operatorname{Fix}(y)$ is disjoint from $S_k(x)$ for every $k \in \mathbb{N}$.

7. **4-Class Delsarte LP Farkas Certificate on $R_{uv}$:** For all $a_2, a_3 \in \mathbb{Q}$,
   $$1 + a_2 + a_3 = \frac{3584}{9} - 385\!\left(1 - \frac{a_2}{495} - \frac{a_3}{55}\right) - \frac{110}{9}\!\left(1 - \frac{a_2}{55} + \frac{27 a_3}{55}\right),$$
   and the primal vector $(1, 0, 385, \frac{55}{9}, \frac{55}{9})$ sums to $\frac{3584}{9}$ and satisfies the three explicit rational dual-eigenmatrix Delsarte LP eigenvalue nonnegativity inequalities $Q^\top a \ge 0$ (checked as the normalized linear forms $(L a)_h = (Q^\top a)_h / m_h \ge 0$ with $L_{h, i} = P_{h, i}/k_i$, valencies $k_i$ and multiplicities $m_h > 0$, on candidate inner distributions, not association-scheme Krein parameters $q_{ij}^k \ge 0$).

8. **Rational Objective-400, Block-PSD, and Scalar Delsarte LP Eigenvalue Checks Across Rooted Branches:** The listed rational objective-$400$ sums, selected block-PSD quadratic-form inequalities, and scalar dual-eigenmatrix Delsarte LP eigenvalue inequalities $Q^\top a \ge 0$ (in the vertex-rooted branches only for the eigenvalues $7$ and $-8$; not association-scheme Krein parameters) hold across both vertex-rooted $\mathcal{T}(v_0)$ branches — $(1, 0, 399)$ and $(0, 8, 392)$ — and both edge-rooted $\mathcal{T}(e)$ branches — $(1, 0, 0, 7, 392)$ and $(0, 0, 8, 8, 384)$. (This checks the explicit rational witnesses without assembling a full feasible rooted moment matrix.)

9. **$C_{15}$ $E_7 \succeq 0$ Spectral Cut ($24 \to 17$):** Under the explicit $C_{15}$ Schur character-integrality and abelian orbit-disjointness predicate `c15SchurAdmissible` on $(a_1(5), a_1(15)) \in \mathbb{N}^2$ (requiring $a_1(5) = 50 + 75 t_x \le 500$, integral nonnegative $C_{15}$-multiplicities in $V_7$ and $V_{-8}$, and $a_1(5) = 5 + 15 k_x$, $a_1(15) = 5 + 15 k_g$ with $4 k_g + 2 k_x \le 216$), exactly $24$ pairs satisfy `c15SchurAdmissible`, and imposing $a_1(15) \le 500$ leaves exactly $17$.

10. **Universal Non-Perfect Wreath-Product Obstruction:** For every $q \ge 3$, $r \ge 1$, non-perfect finite group $G$, and balanced block partition $\operatorname{block} : \operatorname{Fin} q \to G$ of block size $r$, no normalized depth-2 matching system $M$ of order $q$ satisfies $M.P_{x, y} \in S_r \wr G$ for all $x, y \in \operatorname{Fin} q$.

11. **Non-Perfectness of All Nontrivial Groups Dividing $56$:** Every finite group $G$ with $|G| \mid 56$ and $|G| \ge 2$ is not perfect.

12. **Elimination of All $28$ Nontrivial Regular Block Groups Dividing $56$:** For every finite group $G$ of order $m \mid 56$ ($m \ge 2$) and every balanced block partition $\operatorname{block} : \operatorname{Fin} 56 \to G$ of block size $56 / m$, no normalized depth-2 matching system of order $56$ lies in $S_{56/m} \wr G$. (At $r = 1$, $|G| = 56$, this independently proves the regular group-of-derangements case of Smith and Montemanni, 2026; $r \ge 2$ extends to the $15$ proper-divisor block groups.)

13. **Group-Free Half-Fiber Imprimitivity No-Go:** For every even $q \ge 4$ and every subset $B \subseteq \operatorname{Fin} q$ of cardinality $q / 2$, no normalized depth-2 matching system $M$ of order $q$ preserves $\{B, B^c\}$ across all $x, y \in \operatorname{Fin} q$.

14. **Non-Regular Quotient Sign Ambiguity in $S_3$:** There exist permutations $\sigma_1, \sigma_2 \in S_3$ with $\sigma_1(0) = \sigma_2(0) = 1$, $\operatorname{sgn}(\sigma_1) = -1$, and $\operatorname{sgn}(\sigma_2) = +1$.

15. **Exact Post-$F_1$-Normalization Gauge Stabilizer:** For every $q \ge 4$ and distinct anchor indices $z_0 \neq z_1 \in \operatorname{Fin} q$:
    - the gauge action of $S_q \times S_q$ preserves symmetric derangement families;
    - $(\pi, \tau) \in S_q \times S_q$ preserves $P_{z_0, z_1}(z_0) = z_1$ universally across all symmetric derangement families satisfying it if and only if either $\pi$ and $\tau$ both fix $z_0$ and $z_1$ or $\pi$ and $\tau$ both swap $z_0$ and $z_1$;
    - this residual stabilizer has exact cardinality $2((q - 2)!)^2$.

16. **Vertex-Subconstituent $64$-Entry Structure-Constant Identities:** For the supplied $3$-class association-scheme arrays on $\operatorname{Fin} 4$ ($|V| = 3192$, valencies $(1, 55, 56, 3080)$, multiplicities $(1, 56, 1672, 1463)$, eigenmatrix $P^{(v)}$, and $64$-entry table $p^{(v)}$): valencies and multiplicities each sum to $3192$; every $p^{(v)}_{ij}{}^{t} \ge 0$ and $p^{(v)}_{ij}{}^{t} = p^{(v)}_{ji}{}^{t}$; all $64$ triple-sum identities $\sum_h m_h P_{hi} P_{hj} P_{ht} = 3192\, k_t\, p_{ij}^t$, all $64$ eigenmatrix homomorphism identities $P_{hi} P_{hj} = \sum_t p_{ij}^t P_{ht}$, and all $16$ valency-sum identities $\sum_t p_{ij}^t k_t = k_i k_j$ hold in $\mathbb{Z}$. (Certifies the supplied arrays; deriving them from graph incidence on a degree-57 Moore graph is separate.)

17. **Edge-Subconstituent $125$-Entry Structure-Constant Identities:** For the supplied $4$-class association-scheme arrays on $\operatorname{Fin} 5$ ($|V| = 3136$, valencies $(1, 55, 2970, 55, 55)$, multiplicities $(1, 1617, 55, 55, 1408)$, eigenmatrix $P^{(e)}$, and $125$-entry table $p^{(e)}$): valencies and multiplicities each sum to $3136$; every $p^{(e)}_{ij}{}^{t} \ge 0$ and $p^{(e)}_{ij}{}^{t} = p^{(e)}_{ji}{}^{t}$; all $125$ triple-sum identities $\sum_h m_h P_{hi} P_{hj} P_{ht} = 3136\, k_t\, p_{ij}^t$, all $125$ eigenmatrix homomorphism identities $P_{hi} P_{hj} = \sum_t p_{ij}^t P_{ht}$, and all $25$ valency-sum identities $\sum_t p_{ij}^t k_t = k_i k_j$ hold in $\mathbb{Z}$. (Certifies the supplied arrays directly.)

18. **Four-Cell Rational PSD Scan ($0 \le t \le 343$) and Sharp Failure ($344 \le t \le 399$):** For the $4$-cell partition sizes $s(t) = (t, 400 - t, 400 - t, 2450 + t)$, directed edge-count matrix $E(t)$, and compressed $4 \times 4$ spectral numerator matrices $M_7(t)_{ij} = 400 s_i \delta_{ij} + 50 E_{ij} - s_i s_j$ and $M_{-8}(t)_{ij} = 455 s_i \delta_{ij} - 65 E_{ij} + s_i s_j$:
    - for every $t \in \mathbb{Z}$, $\sum_i s_i(t) = 3250$, $E(t)$ is symmetric with row sums $57 s_i(t)$, and $M_7(t), M_{-8}(t)$ are symmetric with zero row sums;
    - for every integer $0 \le t \le 343$, all $15$ nonempty principal minors of $M_7(t)$ and all $15$ of $M_{-8}(t)$ ($10{,}320$ total) are nonnegative, and $x^\top M_7(t) x \ge 0$, $x^\top M_{-8}(t) x \ge 0$ for all $x \in \mathbb{Q}^4$;
    - for every integer $344 \le t \le 399$, the $\{0, 3\}$ principal minor of $M_{-8}(t)$ is strictly negative and there exists $x \in \mathbb{Q}^4$ with $x^\top M_{-8}(t) x < 0$.
    (Certifies the compressed $4$-cell matrices directly.)

19. **Complete $19$-Semiprime Arithmetic-Predicate Census:** Across the supplied arithmetic predicates `cyclicSemiprimeAdmissible` (enforcing $q < p$, post-Ishida prime profiles over $\{3, 5, 7, 11, 13, 19\}$, geodesically closed fixed-subgraph compatibility, Ramanujan-sum Schur integrality across $(\pi_V, \pi_E, V_7, V_{-8})$, non-free displacement equations with Galois invariance, and abelian orbit degree-2 disjointness, without a built-in composite-generator $a_1(g) \le 500$ bound) and `frobeniusSemiprimeAdmissible` (enforcing $q < p$, $q \mid p - 1$, post-Ishida prime profiles, and Frobenius Schur integrality across $(\pi_V, \pi_E, V_7, V_{-8})$, with no composite-generator displacement bound):
    - `cyclicSemiprimeAdmissible` holds only for $(p, q) \in \{(5, 3), (7, 5), (11, 5)\}$ (all $12$ remaining cyclic pairs over $\{3, 5, 7, 11, 13, 19\}$ have $0$ solutions); $C_{15}$ has exactly $24$ unfiltered solutions and $17$ after enforcing $a_1(g) \le 500$; $C_{35}$ has the unique solution $((16, 147, 15), (50, 175, 175), (1, 42, 0))$; and $C_{55}$ has the unique solution $((5, 55, 5), (5, 385, 5), (5, 55, 5))$;
    - `frobeniusSemiprimeAdmissible` holds only for $(p, q) \in \{(7, 3), (13, 3), (11, 5), (19, 3)\}$, with exact solution counts $F_{21}: 6$, $F_{39}: 1$ (unique $((0, 65, 0), (10, 0, 15))$), $F_{55}: 19$, and $F_{57}: 1$ (unique $((1, 57, 0), (10, 0, 15))$).
    (Certifies the supplied arithmetic predicates directly; deriving the $p \in \{11, 13, 19\}$ prime profiles and general $C_{pq}/F_{pq}$ admissibility predicates from `IsMoore57 G` is outside this formalization.)

---

## Conditional Results for Any Degree-57 Moore Graph (`IsMoore57 G`)

Every theorem below assumes a finite diameter-2 Moore graph $\Gamma$ of degree $57$ (`IsMoore57 G`) and proves necessary properties of $\Gamma$ without asserting or implying that $\Gamma$ exists.

20. **Spectral Idempotent Algebra, $\mathbb{Z}_p$-Integrality Scope, and Hoffman Rigidity:**
    - $|V(\Gamma)| = 3250$, $|E(\Gamma)| = 92{,}625$, $E_{57} + E_7 + E_{-8} = I$, and $\operatorname{tr}(E_{57}) = 1$, $\operatorname{tr}(E_7) = 1729$, $\operatorname{tr}(E_{-8}) = 1520$;
    - both $E_7$ and $E_{-8}$ are $\mathbb{Z}_p$-integral for $p \in \{7, 11, 19\}$; at $p = 13$, $E_7$ is $\mathbb{Z}_{13}$-integral while $E_{-8}$ is not; at $p = 2$, $E_{-8}$ is $\mathbb{Z}_2$-integral while $E_7$ is not; and for $p \in \{3, 5\}$, neither is $\mathbb{Z}_p$-integral;
    - every $g \in \operatorname{Aut}(\Gamma)$ with $a_0(g) = 0$ and $a_1(g) = 65$ satisfies $\operatorname{tr}(P_g E_{-8}) = -1$ (existence of such $g$ left open);
    - every coclique $C \subseteq V(\Gamma)$ satisfies $|C| \le 400$, with $|C| = 400$ if and only if every $v \notin C$ has exactly $8$ neighbors in $C$ (Haemers, 1995; Dalfó, 2019).

21. **Neighborhood Faithfulness and Order-$7$, $49$, and $343$ Obstructions (Makhnev and Paduchikh, 2009; Mačaj and Širáň, 2010; Ishida, 2026):**
    - if $h \in \operatorname{Aut}(\Gamma)$ fixes a vertex $v_0$ and all of $N(v_0)$, then $h = 1$;
    - every $x \in \operatorname{Aut}(\Gamma)$ of order $7$ satisfies $a_0(x) \equiv 2 \pmod{7}$, has a star center $c \in \operatorname{Fix}(x)$ adjacent to every other vertex of $\operatorname{Fix}(x)$ with $2 \le a_0(x) \le 58$, and satisfies $\operatorname{tr}(P_x E_{-8}) = 1$, $\operatorname{tr}(P_x E_7) = a_0(x) - 2$, and $a_1(x) = 7 a_0(x) + 35$;
    - no automorphism has order $49$;
    - every subgroup $E \le \operatorname{Aut}(\Gamma)$ of order $49$ fixes exactly $2$ vertices;
    - $\operatorname{Aut}(\Gamma)$ has no subgroup of order $343$, and $343 \nmid |\operatorname{Aut}(\Gamma)|$.

22. **Odd-Order Bound $a_1(g) \le 500$ and Extremal $p = 5$ Equitability:**
    - every odd-order automorphism $g \in \operatorname{Aut}(\Gamma)$ satisfies $a_1(g) \le 500$;
    - every order-$5$ automorphism $g$ with $a_0(g) = 0$ and $a_1(g) = 500$ forces $S_1 = S_1(g)$ and $S_2 = S_2(g)$ to be disjoint of size $500$, $R = (S_1 \cup S_2)^c$ of size $2250$, $e(S_1, S_2) = 5000$, and strict equitability of $(S_1, S_2, R)$ with quotient matrix $[[2, 10, 45], [10, 2, 45], [10, 10, 37]]$.

23. **Order-$3$, Order-$5$, $C_{15}$, Commuting $C_3 \times P_{25}$, and $C_{65}$ Obstructions:**
    - every order-$3$ automorphism $y$ satisfies $a_0(y) = 10$ and $a_1(y) = 0$;
    - every order-$5$ automorphism $x$ satisfies $a_0(x) \in \{0, 5, 50\}$;
    - commuting $x, y \in \operatorname{Aut}(\Gamma)$ of orders $5$ and $3$ force $a_0(x) = 0$, $a_0(y) = 10$, $a_0(xy) = 0$, $\operatorname{ord}(xy) = 15$, $a_1(x) \le 500$, and $a_1(xy) \le 500$;
    - no order-$3$ automorphism centralizes a subgroup of order $25$;
    - no order-$5$ automorphism commutes with an order-$13$ automorphism.

24. **Edge-Subconstituent Coclique Bound:** For every edge $u \sim v$ of $\Gamma$, every coclique $C \subseteq R_{uv}$ satisfies $|C| \le 398$.

25. **Vertex-Subconstituent Coclique Bound:** For every vertex $v_0$ of $\Gamma$, every coclique $C \subseteq \Gamma_2(v_0)$ satisfies $|C| \le 399$.

26. **Bordered-PSD Terwilliger Upper Bound:** For every rational matrix $X \in M_V(\mathbb{Q})$ satisfying $w^\top X w \ge 0$ for all $w \in \mathbb{Q}^V$, $X_{u, v} = 0$ whenever $u \sim v$, and $(\operatorname{tr} X)^2 \le \sum_{u, v \in V} X_{u, v}$, we have $\operatorname{tr}(X) \le 400$.

27. **$R_{uv}$ Regularity and $48 \times 48$ Subgrid Rigidity:** For every edge $u \sim v$ of $\Gamma$, $|R_{uv}| = 3136$ and $\Gamma[R_{uv}]$ is $55$-regular; moreover, every $400$-coclique $C$ disjoint from $\{u, v\}$ satisfies $|C \cap F_u| = 8$, $|C \cap F_v| = 8$, $|C \cap R_{uv}| = 384$, $|F_u \setminus C| = |F_v \setminus C| = 48$, every vertex in $F_u \setminus C$ or $F_v \setminus C$ has exactly $8$ neighbors in $C \cap R_{uv}$, and every vertex in $F_u \cap C$ or $F_v \cap C$ has $0$ neighbors in $C \cap R_{uv}$.

28. **Induced Forest, Induced Bipartite, and Coclique-Packing Bounds:**
    - every induced acyclic subgraph (forest) has at most $499$ vertices;
    - every pair of cocliques $X, Y$ satisfies $|X| + |Y| \le 800$; if $X, Y$ are disjoint and $|X| + |Y| = 800$, then $|X| = |Y| = 400$, $e(X, Y) = 3200$, and every vertex in $X$ (resp. $Y$) has $8$ neighbors in $Y$ (resp. $X$); if $X, Y$ are disjoint with $|X| \le |Y|$ and $|X| + |Y| = 799$, then $|X| = 399$, $|Y| = 400$, and $e(X, Y) = 3192$;
    - any $t$ pairwise disjoint $400$-cocliques satisfy $t \le 7$.

29. **$343$-Intersection Gap and Order-$7$ Projective-Plane Boundary:**
    - any two distinct $400$-cocliques $C_1 \neq C_2$ satisfy $|C_1 \cap C_2| \le 343$;
    - if $|C_1 \cap C_2| = 343$, setting $S = C_1 \cap C_2$, $X = C_1 \setminus C_2$, $Y = C_2 \setminus C_1$, and $W = (C_1 \cup C_2)^c$ yields $|X| = |Y| = 57$, $|W| = 2793$, the order-$7$ projective-plane incidence axioms on $(X, Y)$ (every two distinct vertices of $X$ have a unique common neighbor in $Y$, and dually), strict equitability of $(S, X, Y, W)$ with quotient matrix $[[0, 0, 0, 57], [0, 0, 8, 49], [0, 8, 0, 49], [7, 1, 1, 48]]$, and a bijection between $W$ and the anti-flags $\{(x, y) \in X \times Y : x \nsim y\}$.

30. **Induced $r$-Regular Profile, $n_{\max}(56) = 3192$, and Conditional $9$-Coloring Rigidity:**
    - every induced $r$-regular subgraph $H \subseteq \Gamma$ ($r \le 56$) satisfies $|H| \le n_{\mathrm{PSD}}(r)$;
    - every induced $56$-regular subgraph $H$ satisfies $|H| \le 3192$, with equality if and only if $H = \Gamma_2(v_0)$ for some $v_0 \in V(\Gamma)$, and conversely every $\Gamma_2(v_0)$ is induced $56$-regular of size $3192$;
    - every disjoint pair of cocliques $X, Y$ satisfies $e(X, Y) \le 4(|X| + |Y|)$;
    - every proper $k$-coloring of $\Gamma$ uses $k \ge 9$ colors;
    - in any proper $9$-coloring of $\Gamma$ having $7$ color classes of size $400$, the remaining two color classes $C_1, C_2$ satisfy $|C_1| = |C_2| = 225$, $e(C_1, C_2) = 225$, and every vertex in $C_1$ (resp. $C_2$) has exactly $1$ neighbor in $C_2$ (resp. $C_1$).

31. **Per-Fiber $(28, 28)$ Half-Fiber Imprimitivity No-Go:** Around any vertex $v_0 \in V(\Gamma)$, there is no choice of $28$-element subsets $B_u \subseteq N(u) \setminus \{v_0\}$ (for each $u \in N(v_0)$) such that for all distinct $u, w \in N(v_0)$, cross-fiber adjacency either maps $B_u$ onto $B_w$ or maps $B_u$ onto $(N(w) \setminus \{v_0\}) \setminus B_w$.

---

## Boundaries Outside This Formalization

- **Literature barriers (`E1`–`E2`):** (`E1`) general non-cyclic $p$-group Broué–Bouc–Thévenaz Brauer-quotient lattice decompositions (Broué, 1985); (`E2`) isomorphism of the order-$7$ projective plane $(X, Y)$ at $|C_1 \cap C_2| = 343$ to $\mathrm{PG}(2, 7)$ (Pierce, 1953; Hall, 1953).
- **Remaining unformalized derivations:** assembling the checked rooted witnesses in Item 8 into a full feasible rooted moment matrix; deriving $P^{(v)}$, $P^{(e)}$, $E(t)$, the $p \in \{11, 13, 19\}$ prime profiles, and general $C_{pq}/F_{pq}$ character-orthogonality identities from graph incidence on `IsMoore57 G`; and small finite auxiliary Python certificates ($p = 7$ $8$-cell intervals, $C_7 \times C_7$ profiles, $2$-/$9$-cell checks, $50$-vertex Hoffman–Singleton witness, and Sidon/Petersen census).
