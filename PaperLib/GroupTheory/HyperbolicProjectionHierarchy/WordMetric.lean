module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Geometry.Group.WordMetric

/-!
# Signed Word Metrics, Cayley Distance Identity, Undistorted Subgroups, and Dyadic Distortion

For a group $G$ and $P \subseteq G$, the signed word length $|g|_P \in \mathbb{N}$ is the minimum
length of a list in $P \cup P^{-1}$ with product $g$, inducing $d_P(g, h) = |g^{-1} h|_P$. When
$\langle P \rangle = G$, $d_P$ defines `Group.wordMetricSpace`, agrees with
`Group.Generators.wordLength` and `(SimpleGraph.mulCayley P).dist`, and yields countability of
finitely generated groups. Changing finite generating sets gives an $(L, 0)$-quasi-isometry,
subgroup inclusions are $M$-Lipschitz, undistortion (`Subgroup.IsUndistortedWRT`,
`Subgroup.IsUndistorted`) is generator-independent, direct factors $G_1 \times \{1\}$ are
undistorted, and $H = \langle A \rangle \le G = \langle A, T \rangle \le \mathrm{GL}_2(\mathbb{Q})$
satisfies $T^n A T^{-n} = A^{2^n}$ and is exponentially distorted.

## Main declarations

- `Group.signedWordLength`, `Group.signedWordDist`, `Group.wordMetricSpace`,
  `Group.signedWordLength_eq_generators_wordLength`,
  `Group.wordMetricSpace_eq_normedGroup_toMetricSpace`
- `Group.connected_mulCayley`, `Group.mulCayley_dist_eq_signedWordDist`,
  `Group.mulCayley_metricSpace_eq_wordMetricSpace`, `Group.countable_of_fg`,
  `Group.closure_multiplicative_int_singleton_one`
- `MonoidHom.signedWordLength_apply_le`, `MonoidHom.signedWordDist_apply_le`,
  `Group.exists_isQuasiIsometry_id_wordMetricSpace`,
  `Group.exists_isQuasiIsometricEmbedding_id_wordMetricSpace`, `Subgroup.subtypeLipschitzConst`,
  `Subgroup.lipschitz_signedWordDist_subtype`, `Subgroup.lipschitzWith_subtype_wordMetricSpace`
- `Subgroup.IsUndistortedWRT`, `Subgroup.IsUndistorted`, `Subgroup.isUndistortedWRT_congr`,
  `Subgroup.isUndistorted_iff_isUndistortedWRT`, `Subgroup.isUndistortedWRT_inl_prod`,
  `Subgroup.isUndistorted_inl_prod`
- `Group.dyadicShearA`, `Group.dyadicScaleT`, `Group.dyadicAffineGroup`,
  `Group.dyadicShearInAffine`, `Group.dyadicScaleT_pow_conj_dyadicShearA`,
  `Group.signedWordLength_dyadicShearGen_two_pow`,
  `Group.signedWordLength_dyadicAffineA_two_pow_le`,
  `Group.not_isUndistortedWRT_dyadicShearInAffine`, `Group.not_isUndistorted_dyadicShearInAffine`
-/

@[expose] public section

open scoped ENNReal MatrixGroups NNReal Pointwise

/-! ### 1. Signed Word Length, Left-Invariant Word Metric, and Cayley Distance Identity -/

namespace Group
section WordLength
variable {G : Type*} [Group G]

/-- Signed word length $|g|_P \in \mathbb{N}$ of $g \in G$ as the infimum of lengths of lists in
$P \cup P^{-1}$ with product $g$. -/
noncomputable def signedWordLength (P : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = n ∧ l.prod = g}

/-- Definitional unfolding of `Group.signedWordLength`. -/
theorem signedWordLength_def (P : Set G) (g : G) : signedWordLength P g =
    sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = n ∧ l.prod = g} := rfl

private lemma inv_mem_union_inv {P : Set G} {s : G} (hs : s ∈ P ∪ P⁻¹) : s⁻¹ ∈ P ∪ P⁻¹ :=
  hs.elim (fun h ↦ Or.inr (Set.inv_mem_inv.mpr h)) (fun h ↦ Or.inl (by simpa using h))

/-- Membership $g \in \langle P \rangle$ iff $g$ is the product of a list in $P \cup P^{-1}$. -/
theorem mem_closure_iff_exists_list_prod {P : Set G} {g : G} :
    g ∈ Subgroup.closure P ↔ ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.prod = g := by
  refine ⟨fun hg ↦ Subgroup.closure_induction
    (fun x hx ↦ ⟨[x], fun s hs ↦ Or.inl ((List.mem_singleton.mp hs) ▸ hx), List.prod_singleton⟩)
    ⟨[], by simp, List.prod_nil⟩
    (fun _ _ _ _ ⟨lx, hlx, hpx⟩ ⟨ly, hly, hpy⟩ ↦ ⟨lx ++ ly,
      fun s hs ↦ (List.mem_append.mp hs).elim (hlx s) (hly s), by rw [List.prod_append, hpx, hpy]⟩)
    (fun _ _ ⟨lx, hlx, hpx⟩ ↦ ⟨(lx.map Inv.inv).reverse, fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact inv_mem_union_inv (hlx t ht), by rw [← List.prod_inv_reverse, hpx]⟩) hg, ?_⟩
  rintro ⟨l, hl, rfl⟩
  induction l with
  | nil => exact one_mem _
  | cons s l ih =>
    rw [List.prod_cons]; refine mul_mem ?_ (ih fun t ht ↦ hl t (List.mem_cons_of_mem s ht))
    exact (hl s List.mem_cons_self).elim (fun hs ↦ Subgroup.subset_closure hs) fun hs ↦ by
      rw [← inv_inv s]; exact inv_mem (Subgroup.subset_closure (Set.mem_inv.mp hs))

/-- Every signed word $l$ in $P \cup P^{-1}$ bounds `signedWordLength P l.prod` by `l.length`. -/
theorem signedWordLength_prod_le {P : Set G} {l : List G} (hl : ∀ s ∈ l, s ∈ P ∪ P⁻¹) :
    signedWordLength P l.prod ≤ l.length := Nat.sInf_le ⟨l, hl, rfl, rfl⟩

private lemma exists_list_prod_of_mem_closure {P : Set G} {g : G} (hg : g ∈ Subgroup.closure P) :
    ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = signedWordLength P g ∧ l.prod = g := by
  obtain ⟨l₀, hl₀, hp₀⟩ := mem_closure_iff_exists_list_prod.mp hg
  have hne : {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = n ∧ l.prod = g}.Nonempty :=
    ⟨l₀.length, l₀, hl₀, rfl, hp₀⟩
  exact Nat.sInf_mem hne

/-- When $\langle P \rangle = G$, every $g \in G$ is the product of a list in $P \cup P^{-1}$ of
length `signedWordLength P g`. -/
theorem exists_list_prod_eq_signedWordLength {P : Set G} (hP : Subgroup.closure P = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = signedWordLength P g ∧ l.prod = g :=
  exists_list_prod_of_mem_closure (hP ▸ Subgroup.mem_top g)

/-- When $\langle P \rangle = G$, `signedWordLength P g ≤ n` iff $g$ is a product of at most $n$
elements of $P \cup P^{-1}$. -/
theorem signedWordLength_le_iff {P : Set G} (hP : Subgroup.closure P = ⊤) {g : G} {n : ℕ} :
    signedWordLength P g ≤ n ↔
      ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length ≤ n ∧ l.prod = g := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hlen, hp⟩ ↦ hp ▸ (signedWordLength_prod_le hl).trans hlen⟩
  obtain ⟨l, hl, hlen, hp⟩ := exists_list_prod_eq_signedWordLength hP g; exact ⟨l, hl, hlen ▸ h, hp⟩

@[simp, grind =] theorem signedWordLength_one (P : Set G) : signedWordLength P (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (signedWordLength_prod_le (P := P) (l := []) (by simp))

private lemma signedWordLength_eq_zero_of_mem_closure {P : Set G} {g : G}
    (hg : g ∈ Subgroup.closure P)
    (h0 : signedWordLength P g = 0) : g = 1 := by
  obtain ⟨l, _, hlen, rfl⟩ := exists_list_prod_of_mem_closure hg
  rw [List.eq_nil_of_length_eq_zero (hlen.trans h0), List.prod_nil]

@[simp, grind =] theorem signedWordLength_inv (P : Set G) (g : G) :
    signedWordLength P g⁻¹ = signedWordLength P g := by
  have hsub : ∀ {x : G},
      {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = n ∧ l.prod = x} ⊆
      {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = n ∧ l.prod = x⁻¹} := by
    rintro x n ⟨l, hl, rfl, rfl⟩
    refine ⟨(l.map Inv.inv).reverse, fun s hs ↦ ?_, by simp, (List.prod_inv_reverse l).symm⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact inv_mem_union_inv (hl t ht)
  exact congrArg sInf (Set.Subset.antisymm (by simpa using hsub (x := g⁻¹)) hsub)

@[simp, grind =] theorem signedWordLength_inv_set (P : Set G) (g : G) :
    signedWordLength P⁻¹ g = signedWordLength P g := by
  simp only [signedWordLength, inv_inv, Set.union_comm]

@[simp, grind =] theorem signedWordLength_union_inv (P : Set G) (g : G) :
    signedWordLength (P ∪ P⁻¹) g = signedWordLength P g := by
  have hunion : (P ∪ P⁻¹) ∪ (P ∪ P⁻¹)⁻¹ = P ∪ P⁻¹ := by ext x; simp
  simp only [signedWordLength, hunion]

/-- Every element of $P$ has word length at most $1$ with respect to $P$. -/
theorem signedWordLength_le_one_of_mem {P : Set G} {s : G} (hs : s ∈ P) :
    signedWordLength P s ≤ 1 := by
  simpa using signedWordLength_prod_le (P := P) (l := [s])
    (fun x hx ↦ Or.inl ((List.mem_singleton.mp hx) ▸ hs))

/-- Every non-identity element of $P$ has word length $1$ with respect to $P$. -/
theorem signedWordLength_eq_one_of_mem {P : Set G} {s : G} (hs : s ∈ P) (hs1 : s ≠ 1) :
    signedWordLength P s = 1 := by
  have hle := signedWordLength_le_one_of_mem hs
  have hne : signedWordLength P s ≠ 0 :=
    fun h0 ↦ hs1 (signedWordLength_eq_zero_of_mem_closure (Subgroup.subset_closure hs) h0)
  omega

/-- Bridge to `Mathlib.Geometry.Group.WordMetric`: when $\langle P \rangle = G$,
`Group.signedWordLength` coincides with `(Group.Generators.ofSet hP).wordLength`. -/
theorem signedWordLength_eq_generators_wordLength {P : Set G} (hP : Subgroup.closure P = ⊤)
    (g : G) :
    signedWordLength P g = (Generators.ofSet hP).wordLength g := by
  have hmap : ∀ w : List (P × Bool), ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧
      l.length = w.length ∧ l.prod = (Generators.ofSet hP).wordProd w := fun w ↦ by
    induction w with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons p w ih =>
      obtain ⟨l, hl, hlw, hpw⟩ := ih
      refine ⟨cond p.2 (p.1 : G) (p.1 : G)⁻¹ :: l, fun s hs ↦ ?_, by simp [hlw],
        by rw [List.prod_cons, Generators.wordProd_cons, Generators.ofSet_val, hpw]⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · cases p.2 <;> [exact Or.inr (Set.inv_mem_inv.mpr p.1.property); exact Or.inl p.1.property]
      · exact hl s hs'
  apply le_antisymm
  · obtain ⟨w, hlen, rfl⟩ := (Generators.wordLength_le_iff (Generators.ofSet hP) g).mp le_rfl
    obtain ⟨l, hl, hlw, hpw⟩ := hmap w
    exact (hpw ▸ signedWordLength_prod_le hl).trans (hlw.trans_le hlen)
  · obtain ⟨l, hl, hlen, rfl⟩ := exists_list_prod_eq_signedWordLength hP g
    rw [← hlen, Generators.wordLength_le_iff]; clear hlen
    induction l with
    | nil => exact ⟨[], le_rfl, Generators.wordProd_nil _⟩
    | cons s l ih =>
      obtain ⟨w, hwlen, hwp⟩ := ih (fun t ht ↦ hl t (List.mem_cons_of_mem s ht))
      classical
      by_cases hsP : s ∈ P
      · refine ⟨(⟨s, hsP⟩, true) :: w, Nat.succ_le_succ hwlen, ?_⟩
        rw [Generators.wordProd_cons, Generators.ofSet_val, Bool.cond_true, hwp, List.prod_cons]
      · have hsInv : s⁻¹ ∈ P := (hl s List.mem_cons_self).elim (fun h ↦ absurd h hsP) Set.mem_inv.mp
        refine ⟨(⟨s⁻¹, hsInv⟩, false) :: w, Nat.succ_le_succ hwlen, ?_⟩
        rw [Generators.wordProd_cons, Generators.ofSet_val, Bool.cond_false, inv_inv, hwp,
          List.prod_cons]

/-- When $\langle P \rangle = G$, `signedWordLength P g = 0` iff $g = 1$. -/
theorem signedWordLength_eq_zero_iff {P : Set G} (hP : Subgroup.closure P = ⊤) {g : G} :
    signedWordLength P g = 0 ↔ g = 1 := by
  rw [signedWordLength_eq_generators_wordLength hP, Generators.wordLength_eq_zero_iff]

/-- When $\langle P \rangle = G$, $|g h|_P \le |g|_P + |h|_P$ for all $g, h \in G$. -/
theorem signedWordLength_mul_le {P : Set G} (hP : Subgroup.closure P = ⊤) (g h : G) :
    signedWordLength P (g * h) ≤ signedWordLength P g + signedWordLength P h := by
  simp only [signedWordLength_eq_generators_wordLength hP]
  exact (Generators.ofSet hP).wordLength_mul_le g h

/-- When $\langle P \rangle = G$, $|g^n|_P \le n |g|_P$ for all $g \in G$ and $n \in \mathbb{N}$. -/
theorem signedWordLength_pow_le {P : Set G} (hP : Subgroup.closure P = ⊤) (g : G) (n : ℕ) :
    signedWordLength P (g ^ n) ≤ n * signedWordLength P g := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul, add_comm (k * signedWordLength P g)]
    exact (signedWordLength_mul_le hP g (g ^ k)).trans (Nat.add_le_add_left ih _)

/-- Integer-power bound $|g^m|_P \le |m| \cdot |g|_P$ when $\langle P \rangle = G$. -/
theorem signedWordLength_zpow_le {P : Set G} (hP : Subgroup.closure P = ⊤) (g : G) (m : ℤ) :
    signedWordLength P (g ^ m) ≤ m.natAbs * signedWordLength P g := by
  rcases Int.natAbs_eq m with hm | hm
  · nth_rw 1 [hm]; rw [zpow_natCast]; exact signedWordLength_pow_le hP g m.natAbs
  · nth_rw 1 [hm]
    rw [zpow_neg, zpow_natCast, signedWordLength_inv]; exact signedWordLength_pow_le hP g m.natAbs

/-- Left-invariant word distance $d_P(g, h) = |g^{-1} h|_P \in \mathbb{N}$ on $G$. -/
noncomputable def signedWordDist (P : Set G) (g h : G) : ℕ := signedWordLength P (g⁻¹ * h)

/-- Definitional unfolding of `Group.signedWordDist`. -/
theorem signedWordDist_def (P : Set G) (g h : G) :
    signedWordDist P g h = signedWordLength P (g⁻¹ * h) := rfl

@[simp, grind =] theorem signedWordDist_self (P : Set G) (g : G) : signedWordDist P g g = 0 := by
  simp [signedWordDist]

/-- Symmetry $d_P(g, h) = d_P(h, g)$ of the word distance. -/
theorem signedWordDist_comm (P : Set G) (g h : G) :
    signedWordDist P g h = signedWordDist P h g := by
  rw [signedWordDist, signedWordDist, ← signedWordLength_inv, mul_inv_rev, inv_inv]

@[simp, grind =] theorem signedWordDist_mul_left (P : Set G) (z g h : G) :
    signedWordDist P (z * g) (z * h) = signedWordDist P g h := by
  rw [signedWordDist, mul_inv_rev, mul_assoc, inv_mul_cancel_left, signedWordDist]

@[simp, grind =] theorem signedWordDist_one_left (P : Set G) (g : G) :
    signedWordDist P 1 g = signedWordLength P g := by simp [signedWordDist]

@[simp, grind =] theorem signedWordDist_one_right (P : Set G) (g : G) :
    signedWordDist P g 1 = signedWordLength P g := by
  rw [signedWordDist_comm, signedWordDist_one_left]

/-- When $\langle P \rangle = G$, $d_P(g, h) = 0$ iff $g = h$. -/
theorem signedWordDist_eq_zero_iff {P : Set G} (hP : Subgroup.closure P = ⊤) {g h : G} :
    signedWordDist P g h = 0 ↔ g = h := by
  rw [signedWordDist, signedWordLength_eq_zero_iff hP, inv_mul_eq_one]

/-- Triangle inequality $d_P(g, k) \le d_P(g, h) + d_P(h, k)$ when $\langle P \rangle = G$. -/
theorem signedWordDist_triangle {P : Set G} (hP : Subgroup.closure P = ⊤) (g h k : G) :
    signedWordDist P g k ≤ signedWordDist P g h + signedWordDist P h k := by
  rw [signedWordDist, show g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) by simp [mul_assoc]]
  exact signedWordLength_mul_le hP (g⁻¹ * h) (h⁻¹ * k)

/-- Real-valued left-invariant word `MetricSpace` on $G$ for $\langle P \rangle = G$. -/
@[instance_reducible]
noncomputable def wordMetricSpace {P : Set G} (hP : Subgroup.closure P = ⊤) : MetricSpace G where
  dist g h := (signedWordDist P g h : ℝ)
  dist_self g := by simp
  dist_comm g h := by exact_mod_cast signedWordDist_comm P g h
  dist_triangle g h k := by exact_mod_cast signedWordDist_triangle hP g h k
  edist g h := (signedWordDist P g h : ℝ≥0∞)
  edist_dist g h := by simp
  eq_of_dist_eq_zero {g h} h0 := (signedWordDist_eq_zero_iff hP).mp (by exact_mod_cast h0)

/-- Definitional unfolding of the `Dist` component of `Group.wordMetricSpace`. -/
theorem wordMetricSpace_def {P : Set G} (hP : Subgroup.closure P = ⊤) :
    (wordMetricSpace hP).toDist = ⟨fun g h ↦ (signedWordDist P g h : ℝ)⟩ := rfl

/-- Pointwise distance in `Group.wordMetricSpace hP` equals `(signedWordDist P g h : ℝ)`. -/
theorem wordMetricSpace_dist_eq {P : Set G} (hP : Subgroup.closure P = ⊤) (g h : G) :
    @Dist.dist G (wordMetricSpace hP).toDist g h = (signedWordDist P g h : ℝ) := rfl

/-- Bridge to `Mathlib.Geometry.Group.WordMetric`: `wordMetricSpace hP` equals
`(Group.Generators.ofSet hP).normedGroup.toMetricSpace`. -/
theorem wordMetricSpace_eq_normedGroup_toMetricSpace {P : Set G} (hP : Subgroup.closure P = ⊤) :
    wordMetricSpace hP = (Generators.ofSet hP).normedGroup.toMetricSpace := by
  refine MetricSpace.ext (Dist.ext (funext₂ fun g h ↦ ?_))
  let _ : NormedGroup G := (Generators.ofSet hP).normedGroup
  change (signedWordDist P g h : ℝ) = dist g h; rw [dist_eq_norm_inv_mul]
  exact congrArg Nat.cast (signedWordLength_eq_generators_wordLength hP (g⁻¹ * h))

private lemma mulCayley_walk_of_list {P : Set G} :
    ∀ (g : G) (l : List G), (∀ s ∈ l, s ∈ P ∪ P⁻¹) →
      ∃ w : (SimpleGraph.mulCayley P).Walk g (g * l.prod), w.length ≤ l.length
  | g, [], _ => ⟨SimpleGraph.Walk.nil.copy rfl (by rw [List.prod_nil, mul_one]),
      by rw [SimpleGraph.Walk.length_copy]; exact le_rfl⟩
  | g, s :: l, hl => by
    have hl' : ∀ t ∈ l, t ∈ P ∪ P⁻¹ := fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
    by_cases hs1 : s = 1
    · subst hs1; obtain ⟨w, hw⟩ := mulCayley_walk_of_list g l hl'
      refine ⟨w.copy rfl (by rw [List.prod_cons, one_mul]), ?_⟩
      rw [SimpleGraph.Walk.length_copy, List.length_cons]; exact hw.trans (Nat.le_succ _)
    · obtain ⟨w, hw⟩ := mulCayley_walk_of_list (g * s) l hl'
      have hadj : (SimpleGraph.mulCayley P).Adj g (g * s) :=
        (SimpleGraph.mulCayley_adj P g (g * s)).mpr ⟨fun heq ↦ hs1 (mul_eq_left.mp heq.symm),
          (hl s List.mem_cons_self).elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (by simpa using Set.mem_inv.mp h))⟩
      refine ⟨(SimpleGraph.Walk.cons hadj w).copy rfl (by rw [List.prod_cons, mul_assoc]), ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, List.length_cons]
      exact Nat.succ_le_succ hw

private lemma list_of_mulCayley_walk {P : Set G} :
    ∀ {g h : G} (w : (SimpleGraph.mulCayley P).Walk g h),
      ∃ l : List G, (∀ s ∈ l, s ∈ P ∪ P⁻¹) ∧ l.length = w.length ∧ l.prod = g⁻¹ * h
  | _, _, .nil => ⟨[], by simp, rfl, by simp⟩
  | u, h, .cons (v := v) hadj q => by
    obtain ⟨l, hl, hlen, hp⟩ := list_of_mulCayley_walk q
    have hstep : u⁻¹ * v ∈ P ∪ P⁻¹ := ((SimpleGraph.mulCayley_adj P u v).mp hadj).2.elim Or.inl
      (fun h ↦ Or.inr (Set.mem_inv.mpr (by simpa using h)))
    exact ⟨(u⁻¹ * v) :: l, fun s hs ↦ (List.mem_cons.mp hs).elim (· ▸ hstep) (hl s),
      by simp [hlen], by rw [List.prod_cons, hp, ← mul_assoc, mul_inv_cancel_right]⟩

/-- When $\langle P \rangle = G$, the Cayley graph `SimpleGraph.mulCayley P` is connected. -/
theorem connected_mulCayley {P : Set G} (hP : Subgroup.closure P = ⊤) :
    (SimpleGraph.mulCayley P).Connected where
  preconnected g h := by
    obtain ⟨l, hl, _, hp⟩ := exists_list_prod_eq_signedWordLength hP (g⁻¹ * h)
    obtain ⟨w, _⟩ := mulCayley_walk_of_list g l hl
    exact ⟨w.copy rfl (by rw [hp, mul_inv_cancel_left])⟩

/-- When $\langle P \rangle = G$, `(SimpleGraph.mulCayley P).dist` equals
`Group.signedWordDist P`. -/
theorem mulCayley_dist_eq_signedWordDist {P : Set G} (hP : Subgroup.closure P = ⊤) (g h : G) :
    (SimpleGraph.mulCayley P).dist g h = signedWordDist P g h := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen, hp⟩ := exists_list_prod_eq_signedWordLength hP (g⁻¹ * h)
    obtain ⟨w, hw⟩ := mulCayley_walk_of_list g l hl
    let hw' : (SimpleGraph.mulCayley P).Walk g h := w.copy rfl (by rw [hp, mul_inv_cancel_left])
    have hlen' : hw'.length = w.length := SimpleGraph.Walk.length_copy w _ _
    exact (SimpleGraph.dist_le hw').trans (hlen' ▸ hw.trans_eq hlen)
  · have hconn := connected_mulCayley hP
    obtain ⟨l, hl, hlen, hp⟩ := list_of_mulCayley_walk (hconn.geodesicWalk g h)
    exact (hp ▸ signedWordLength_prod_le hl).trans_eq (hlen.trans (hconn.geodesicWalk_length g h))

/-- When $\langle P \rangle = G$, `(SimpleGraph.mulCayley P).dist g h =`
`signedWordLength P (g⁻¹ * h)`. -/
theorem mulCayley_dist_eq_signedWordLength {P : Set G} (hP : Subgroup.closure P = ⊤) (g h : G) :
    (SimpleGraph.mulCayley P).dist g h = signedWordLength P (g⁻¹ * h) :=
  mulCayley_dist_eq_signedWordDist hP g h

/-- The shortest-walk vertex `MetricSpace` of `SimpleGraph.mulCayley P` equals
`Group.wordMetricSpace hP`. -/
theorem mulCayley_metricSpace_eq_wordMetricSpace {P : Set G} (hP : Subgroup.closure P = ⊤) :
    (connected_mulCayley hP).metricSpace = wordMetricSpace hP :=
  MetricSpace.ext (Dist.ext (funext₂ fun g h ↦
    congrArg Nat.cast (mulCayley_dist_eq_signedWordDist hP g h)))

/-- Every finitely generated group is countable. -/
theorem countable_of_fg [Group.FG G] : Countable G := by
  obtain ⟨n, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
  exact Q.wordProd_surjective.countable

end WordLength

/-- The singleton `{Multiplicative.ofAdd (1 : ℤ)}` generates `Multiplicative ℤ`. -/
theorem closure_multiplicative_int_singleton_one :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ Subgroup.mem_closure_singleton.mpr
    ⟨g.toAdd, by rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

end Group

/-! ### 2. Homomorphism Word Bounds, Generator-Change Quasi-Isometries, and Undistortion -/

namespace MonoidHom
variable {H G : Type*} [Group H] [Group G]

/-- Letter-substitution word-length bound along $f : H \to^* G$: if $\langle P \rangle = H$,
$\langle Q \rangle = G$, and $|f(p)|_Q \le M$ for all $p \in P$, then $|f(x)|_Q \le M |x|_P$. -/
theorem signedWordLength_apply_le (f : H →* G) {P : Set H} (hP : Subgroup.closure P = ⊤)
    {Q : Set G} (hQ : Subgroup.closure Q = ⊤) {M : ℕ}
    (hM : ∀ p ∈ P, Group.signedWordLength Q (f p) ≤ M) (x : H) :
    Group.signedWordLength Q (f x) ≤ M * Group.signedWordLength P x := by
  obtain ⟨l, hl, hlen, rfl⟩ := Group.exists_list_prod_eq_signedWordLength hP x
  rw [← hlen]; clear hlen
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.prod_cons, map_mul, List.length_cons, Nat.mul_succ, add_comm (M * l.length)]
    have hs : Group.signedWordLength Q (f s) ≤ M :=
      (hl s List.mem_cons_self).elim (hM s) fun hsInv ↦ by
      rw [← inv_inv s, map_inv, Group.signedWordLength_inv]; exact hM s⁻¹ (Set.mem_inv.mp hsInv)
    exact (Group.signedWordLength_mul_le hQ (f s) (f l.prod)).trans
      (Nat.add_le_add hs (ih fun t ht ↦ hl t (List.mem_cons_of_mem s ht)))

/-- Letter-substitution word-distance bound along $f : H \to^* G$. -/
theorem signedWordDist_apply_le (f : H →* G) {P : Set H} (hP : Subgroup.closure P = ⊤)
    {Q : Set G} (hQ : Subgroup.closure Q = ⊤) {M : ℕ}
    (hM : ∀ p ∈ P, Group.signedWordLength Q (f p) ≤ M) (x y : H) :
    Group.signedWordDist Q (f x) (f y) ≤ M * Group.signedWordDist P x y := by
  simpa only [Group.signedWordDist, map_mul, map_inv] using
    f.signedWordLength_apply_le hP hQ hM (x⁻¹ * y)

end MonoidHom

namespace Group
section GeneratorChange
variable {G : Type*} [Group G]

/-- For finite generating subsets $P, Q \subseteq G$, there exists $L \ge 1$ such that
$\mathrm{id} : (G, d_P) \to (G, d_Q)$ is an $(L, 0)$-quasi-isometry. -/
theorem exists_isQuasiIsometry_id_wordMetricSpace {P Q : Set G} (hP_fin : P.Finite)
    (hP : Subgroup.closure P = ⊤) (hQ_fin : Q.Finite) (hQ : Subgroup.closure Q = ⊤) :
    ∃ L : ℝ, 1 ≤ L ∧ @Metric.IsQuasiIsometry G G (wordMetricSpace hP).toPseudoMetricSpace
      (wordMetricSpace hQ).toPseudoMetricSpace L 0 id := by
  let A : Set ℕ := insert 1 ((signedWordLength Q '' P) ∪ (signedWordLength P '' Q))
  have hA_bdd : BddAbove A := (((hP_fin.image _).union (hQ_fin.image _)).insert 1).bddAbove
  let M : ℕ := sSup A
  have hL1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_csSup hA_bdd (Set.mem_insert 1 _)
  have hLpos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hL1
  have hPQ : ∀ p ∈ P, signedWordLength Q p ≤ M :=
    fun p hp ↦ le_csSup hA_bdd (Set.mem_insert_of_mem 1 (Or.inl ⟨p, hp, rfl⟩))
  have hQP : ∀ q ∈ Q, signedWordLength P q ≤ M :=
    fun q hq ↦ le_csSup hA_bdd (Set.mem_insert_of_mem 1 (Or.inr ⟨q, hq, rfl⟩))
  let pP := (wordMetricSpace hP).toPseudoMetricSpace
  let pQ := (wordMetricSpace hQ).toPseudoMetricSpace
  refine ⟨(M : ℝ), hL1, ?_⟩
  rw [@Metric.isQuasiIsometry_iff G G pP pQ, @Metric.isQuasiIsometricEmbedding_iff G G pP pQ]
  refine ⟨⟨hL1, le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨y, by simp⟩⟩
  change (M : ℝ)⁻¹ * (signedWordDist P x y : ℝ) - 0 ≤ (signedWordDist Q x y : ℝ) ∧
    (signedWordDist Q x y : ℝ) ≤ (M : ℝ) * (signedWordDist P x y : ℝ) + 0
  have hhi : (signedWordDist Q x y : ℝ) ≤ (M : ℝ) * (signedWordDist P x y : ℝ) := by
    exact_mod_cast (MonoidHom.id G).signedWordDist_apply_le hP hQ hPQ x y
  have hrev : (signedWordDist P x y : ℝ) ≤ (M : ℝ) * (signedWordDist Q x y : ℝ) := by
    exact_mod_cast (MonoidHom.id G).signedWordDist_apply_le hQ hP hQP x y
  have hlo := (mul_le_mul_of_nonneg_left hrev (inv_nonneg.mpr hLpos.le)).trans_eq
    (inv_mul_cancel_left₀ hLpos.ne' _)
  exact ⟨by linarith, by linarith⟩

/-- For finite generating subsets $P, Q \subseteq G$, there exists $L \ge 1$ such that
$\mathrm{id} : (G, d_P) \to (G, d_Q)$ is an $(L, 0)$-quasi-isometric embedding. -/
theorem exists_isQuasiIsometricEmbedding_id_wordMetricSpace {P Q : Set G} (hP_fin : P.Finite)
    (hP : Subgroup.closure P = ⊤) (hQ_fin : Q.Finite) (hQ : Subgroup.closure Q = ⊤) :
    ∃ L : ℝ, 1 ≤ L ∧ @Metric.IsQuasiIsometricEmbedding G G (wordMetricSpace hP).toPseudoMetricSpace
      (wordMetricSpace hQ).toPseudoMetricSpace L 0 id := by
  obtain ⟨L, hL, hqi⟩ := exists_isQuasiIsometry_id_wordMetricSpace hP_fin hP hQ_fin hQ
  exact ⟨L, hL, @Metric.IsQuasiIsometry.isQuasiIsometricEmbedding G G
    (wordMetricSpace hP).toPseudoMetricSpace (wordMetricSpace hQ).toPseudoMetricSpace L 0 id hqi⟩

end GeneratorChange
end Group

namespace Subgroup
section Undistorted
variable {G : Type*} [Group G]

/-- Lipschitz constant $M = \max(\{1\} \cup \{|h|_S : h \in S_H\}) \in \mathbb{N}$ for
$(H, d_{S_H}) \hookrightarrow (G, d_S)$. -/
noncomputable def subtypeLipschitzConst (H : Subgroup G) (S_H : Set H) (S : Set G) : ℕ :=
  sSup (insert 1 ((fun h : H ↦ Group.signedWordLength S (h : G)) '' S_H))

theorem subtypeLipschitzConst_def (H : Subgroup G) (S_H : Set H) (S : Set G) :
    H.subtypeLipschitzConst S_H S =
      sSup (insert 1 ((fun h : H ↦ Group.signedWordLength S (h : G)) '' S_H)) := rfl

/-- When $S_H \subseteq H$ is finite, `1 ≤ H.subtypeLipschitzConst S_H S`. -/
theorem one_le_subtypeLipschitzConst (H : Subgroup G) {S_H : Set H} (hSH_fin : S_H.Finite)
    (S : Set G) : 1 ≤ H.subtypeLipschitzConst S_H S :=
  le_csSup (((hSH_fin.image _).insert 1).bddAbove) (Set.mem_insert 1 _)

/-- When $S_H \subseteq H$ is finite, every $h \in S_H$ satisfies
`|h|_S ≤ H.subtypeLipschitzConst S_H S`. -/
theorem signedWordLength_le_subtypeLipschitzConst (H : Subgroup G) {S_H : Set H}
    (hSH_fin : S_H.Finite)
    (S : Set G) {h : H} (hh : h ∈ S_H) :
    Group.signedWordLength S (h : G) ≤ H.subtypeLipschitzConst S_H S :=
  le_csSup (((hSH_fin.image _).insert 1).bddAbove) (Set.mem_insert_of_mem 1 ⟨h, hh, rfl⟩)

/-- For $H = \langle S_H \rangle \le G = \langle S \rangle$ with $S_H$ finite,
$d_S(x, y) \le M \, d_{S_H}(x, y)$ for $M = \max(\{1\} \cup \{|h|_S : h \in S_H\})$. -/
theorem lipschitz_signedWordDist_subtype (H : Subgroup G) {S_H : Set H} (hSH_fin : S_H.Finite)
    (hSH : Subgroup.closure S_H = ⊤) {S : Set G} (hS : Subgroup.closure S = ⊤) (x y : H) :
    Group.signedWordDist S (x : G) (y : G) ≤
      H.subtypeLipschitzConst S_H S * Group.signedWordDist S_H x y :=
  H.subtype.signedWordDist_apply_le hSH hS
    (fun _ hh ↦ H.signedWordLength_le_subtypeLipschitzConst hSH_fin S hh) x y

/-- For $H = \langle S_H \rangle \le G = \langle S \rangle$ with $S_H$ finite,
$(H, d_{S_H}) \to (G, d_S)$ is $M$-Lipschitz for $M = \max(\{1\} \cup \{|h|_S : h \in S_H\})$. -/
theorem lipschitzWith_subtype_wordMetricSpace (H : Subgroup G) {S_H : Set H} (hSH_fin : S_H.Finite)
    (hSH : Subgroup.closure S_H = ⊤) {S : Set G} (hS : Subgroup.closure S = ⊤) :
    @LipschitzWith H G (Group.wordMetricSpace hSH).toPseudoEMetricSpace
      (Group.wordMetricSpace hS).toPseudoEMetricSpace
      (H.subtypeLipschitzConst S_H S : ℝ≥0) H.subtype :=
  @LipschitzWith.of_dist_le_mul H G (Group.wordMetricSpace hSH).toPseudoMetricSpace
    (Group.wordMetricSpace hS).toPseudoMetricSpace (H.subtypeLipschitzConst S_H S : ℝ≥0) H.subtype
    fun x y ↦ by
      change (Group.signedWordDist S (x : G) (y : G) : ℝ) ≤
        (H.subtypeLipschitzConst S_H S : ℝ) * (Group.signedWordDist S_H x y : ℝ)
      exact_mod_cast H.lipschitz_signedWordDist_subtype hSH_fin hSH hS x y

/-- A subgroup $H \le G$ is undistorted with respect to $S_H \subseteq H$ and $S \subseteq G$ if
$(H, d_{S_H}) \hookrightarrow (G, d_S)$ is a quasi-isometric embedding. -/
def IsUndistortedWRT (H : Subgroup G) {S_H : Set H} (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS : Subgroup.closure S = ⊤) : Prop :=
  ∃ L C : ℝ, @Metric.IsQuasiIsometricEmbedding H G (Group.wordMetricSpace hSH).toPseudoMetricSpace
    (Group.wordMetricSpace hS).toPseudoMetricSpace L C H.subtype

theorem isUndistortedWRT_def (H : Subgroup G) {S_H : Set H} (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS : Subgroup.closure S = ⊤) : H.IsUndistortedWRT hSH hS =
      ∃ L C : ℝ, @Metric.IsQuasiIsometricEmbedding H G
        (Group.wordMetricSpace hSH).toPseudoMetricSpace
        (Group.wordMetricSpace hS).toPseudoMetricSpace L C H.subtype := rfl

@[simp, grind =] theorem isUndistortedWRT_iff {H : Subgroup G} {S_H : Set H}
    {hSH : Subgroup.closure S_H = ⊤} {S : Set G} {hS : Subgroup.closure S = ⊤} :
    H.IsUndistortedWRT hSH hS ↔ ∃ L C : ℝ, @Metric.IsQuasiIsometricEmbedding H G
      (Group.wordMetricSpace hSH).toPseudoMetricSpace
      (Group.wordMetricSpace hS).toPseudoMetricSpace L C H.subtype := Iff.rfl

/-- A subgroup $H \le G$ is undistorted in $G$ if $G$ and $H$ admit finite generating sets
$S \subseteq G$ and $S_H \subseteq H$ such that $(H, d_{S_H}) \hookrightarrow (G, d_S)$ is a
quasi-isometric embedding. -/
def IsUndistorted (H : Subgroup G) : Prop :=
  ∃ (S : Set G) (S_H : Set H) (hS : Subgroup.closure S = ⊤) (hSH : Subgroup.closure S_H = ⊤),
    S.Finite ∧ S_H.Finite ∧ H.IsUndistortedWRT hSH hS

theorem isUndistorted_def (H : Subgroup G) : H.IsUndistorted =
    ∃ (S : Set G) (S_H : Set H) (hS : Subgroup.closure S = ⊤) (hSH : Subgroup.closure S_H = ⊤),
      S.Finite ∧ S_H.Finite ∧ H.IsUndistortedWRT hSH hS := rfl

@[simp, grind =] theorem isUndistorted_iff {H : Subgroup G} : H.IsUndistorted ↔
    ∃ (S : Set G) (S_H : Set H) (hS : Subgroup.closure S = ⊤) (hSH : Subgroup.closure S_H = ⊤),
      S.Finite ∧ S_H.Finite ∧ H.IsUndistortedWRT hSH hS := Iff.rfl

/-- If $H \le G$ is undistorted, then the ambient group $G$ is finitely generated. -/
theorem IsUndistorted.fg_ambient {H : Subgroup G} (h : H.IsUndistorted) : Group.FG G := by
  obtain ⟨S, _, hS, _, hS_fin, _, _⟩ := h; exact Group.fg_iff.mpr ⟨S, hS, hS_fin⟩

/-- If $H \le G$ is undistorted, then $H$ is finitely generated. -/
theorem IsUndistorted.fg {H : Subgroup G} (h : H.IsUndistorted) : Group.FG H := by
  obtain ⟨_, S_H, _, hSH, _, hSH_fin, _⟩ := h; exact Group.fg_iff.mpr ⟨S_H, hSH, hSH_fin⟩

private lemma isUndistortedWRT_imp {H : Subgroup G} {S_H S_H' : Set H}
    (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    (hSH'_fin : S_H'.Finite) (hSH' : Subgroup.closure S_H' = ⊤)
    {S S' : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤)
    (hu : H.IsUndistortedWRT hSH hS) : H.IsUndistortedWRT hSH' hS' := by
  obtain ⟨L, C, hqie⟩ := hu
  obtain ⟨LH, _, hqH⟩ :=
    Group.exists_isQuasiIsometricEmbedding_id_wordMetricSpace hSH'_fin hSH' hSH_fin hSH
  obtain ⟨LG, _, hqG⟩ :=
    Group.exists_isQuasiIsometricEmbedding_id_wordMetricSpace hS_fin hS hS'_fin hS'
  let pH := (Group.wordMetricSpace hSH).toPseudoMetricSpace
  let pH' := (Group.wordMetricSpace hSH').toPseudoMetricSpace
  let pS := (Group.wordMetricSpace hS).toPseudoMetricSpace
  let pS' := (Group.wordMetricSpace hS').toPseudoMetricSpace
  exact ⟨LH * L * LG, LG * (L * 0 + C) + 0,
    @Metric.IsQuasiIsometricEmbedding.comp H G G pH' pS pS' (LH * L) (L * 0 + C) LG 0 id H.subtype
      hqG (@Metric.IsQuasiIsometricEmbedding.comp H H G pH' pH pS LH 0 L C H.subtype id hqie hqH)⟩

/-- Generator-independence of subgroup undistortion across finite generating sets $S_H, S_H'$ of
$H$ and $S, S'$ of $G$. -/
theorem isUndistortedWRT_congr {H : Subgroup G} {S_H S_H' : Set H}
    (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    (hSH'_fin : S_H'.Finite) (hSH' : Subgroup.closure S_H' = ⊤)
    {S S' : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤) :
    H.IsUndistortedWRT hSH hS ↔ H.IsUndistortedWRT hSH' hS' :=
  ⟨isUndistortedWRT_imp hSH_fin hSH hSH'_fin hSH' hS_fin hS hS'_fin hS',
    isUndistortedWRT_imp hSH'_fin hSH' hSH_fin hSH hS'_fin hS' hS_fin hS⟩

/-- If $H \le G$ is undistorted, then $H$ is undistorted with respect to every choice of finite
generating subsets $S_H \subseteq H$ and $S \subseteq G$. -/
theorem IsUndistorted.isUndistortedWRT {H : Subgroup G} (hu : H.IsUndistorted)
    {S_H : Set H} (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    H.IsUndistortedWRT hSH hS := by
  obtain ⟨S₀, SH₀, hS₀, hSH₀, hS₀_fin, hSH₀_fin, hu₀⟩ := hu
  exact (isUndistortedWRT_congr hSH₀_fin hSH₀ hSH_fin hSH hS₀_fin hS₀ hS_fin hS).mp hu₀

/-- Given finite generating subsets $S_H \subseteq H$ and $S \subseteq G$, `H.IsUndistorted` is
equivalent to `H.IsUndistortedWRT hSH hS`. -/
theorem isUndistorted_iff_isUndistortedWRT {H : Subgroup G}
    {S_H : Set H} (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    H.IsUndistorted ↔ H.IsUndistortedWRT hSH hS :=
  ⟨fun hu ↦ hu.isUndistortedWRT hSH_fin hSH hS_fin hS,
    fun h ↦ ⟨S, S_H, hS, hSH, hS_fin, hSH_fin, h⟩⟩

/-- In a finite group $G$, every subgroup $H \le G$ is undistorted with respect to any generating
subsets $S_H \subseteq H$ and $S \subseteq G$. -/
theorem isUndistortedWRT_of_finite [Finite G] (H : Subgroup G)
    {S_H : Set H} (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS : Subgroup.closure S = ⊤) : H.IsUndistortedWRT hSH hS := by
  let B : Set ℕ := insert 0 ((Set.range fun p : H × H ↦ Group.signedWordDist S_H p.1 p.2) ∪
    (Set.range fun q : G × G ↦ Group.signedWordDist S q.1 q.2))
  have hB_bdd : BddAbove B := (((Set.finite_range _).union (Set.finite_range _)).insert 0).bddAbove
  let M : ℕ := sSup B
  refine ⟨1, (M : ℝ), ?_⟩
  rw [@Metric.isQuasiIsometricEmbedding_iff H G (Group.wordMetricSpace hSH).toPseudoMetricSpace
    (Group.wordMetricSpace hS).toPseudoMetricSpace]
  refine ⟨le_rfl, Nat.cast_nonneg M, fun x y ↦ ?_⟩
  change (1 : ℝ)⁻¹ * (Group.signedWordDist S_H x y : ℝ) - (M : ℝ) ≤
      (Group.signedWordDist S (x : G) (y : G) : ℝ) ∧
    (Group.signedWordDist S (x : G) (y : G) : ℝ) ≤ 1 * (Group.signedWordDist S_H x y : ℝ) + (M : ℝ)
  have hH : (Group.signedWordDist S_H x y : ℝ) ≤ M := by
    exact_mod_cast le_csSup hB_bdd (Set.mem_insert_of_mem 0 (Or.inl ⟨(x, y), rfl⟩))
  have hG : (Group.signedWordDist S (x : G) (y : G) : ℝ) ≤ M := by
    exact_mod_cast le_csSup hB_bdd (Set.mem_insert_of_mem 0 (Or.inr ⟨((x : G), (y : G)), rfl⟩))
  have hdG : (0 : ℝ) ≤ Group.signedWordDist S (x : G) (y : G) := Nat.cast_nonneg _
  have hdH : (0 : ℝ) ≤ Group.signedWordDist S_H x y := Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- In a finite group $G$, every subgroup $H \le G$ is undistorted. -/
theorem isUndistorted_of_finite [Finite G] (H : Subgroup G) : H.IsUndistorted :=
  ⟨Set.univ, Set.univ, Subgroup.closure_univ, Subgroup.closure_univ, Set.finite_univ,
    Set.finite_univ, H.isUndistortedWRT_of_finite Subgroup.closure_univ Subgroup.closure_univ⟩

end Undistorted

/-! ### 3. Canonical Direct Factor Undistortion -/

section DirectFactor
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- If $\langle S_1 \rangle = G_1$ and $\langle S_2 \rangle = G_2$, then
$(S_1 \times \{1\}) \cup (\{1\} \times S_2)$ generates $G_1 \times G_2$. -/
theorem closure_inl_union_inr {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : Subgroup.closure S₁ = ⊤) (hS₂ : Subgroup.closure S₂ = ⊤) :
    Subgroup.closure (MonoidHom.inl G₁ G₂ '' S₁ ∪ MonoidHom.inr G₁ G₂ '' S₂) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, y⟩ _
  have hx : (x, (1 : G₂)) ∈ Subgroup.closure (MonoidHom.inl G₁ G₂ '' S₁) := by
    rw [← MonoidHom.map_closure, hS₁]; exact ⟨x, Subgroup.mem_top x, rfl⟩
  have hy : ((1 : G₁), y) ∈ Subgroup.closure (MonoidHom.inr G₁ G₂ '' S₂) := by
    rw [← MonoidHom.map_closure, hS₂]; exact ⟨y, Subgroup.mem_top y, rfl⟩
  rw [show (x, y) = (x, (1 : G₂)) * ((1 : G₁), y) by simp]
  exact mul_mem (Subgroup.closure_mono Set.subset_union_left hx)
    (Subgroup.closure_mono Set.subset_union_right hy)

/-- If $\langle S_1 \rangle = G_1$, `(MonoidHom.inl G₁ G₂).rangeRestrict '' S₁` generates
$G_1 \times \{1\}$. -/
theorem closure_rangeRestrict_inl {S₁ : Set G₁} (hS₁ : Subgroup.closure S₁ = ⊤) :
    Subgroup.closure ((MonoidHom.inl G₁ G₂).rangeRestrict '' S₁) = ⊤ := by
  rw [← MonoidHom.map_closure, hS₁]
  exact Subgroup.map_top_of_surjective _ (MonoidHom.inl G₁ G₂).rangeRestrict_surjective

/-- Relative to $S_{H_1} = \mathrm{inl}(S_1)$ and $S = (S_1 \times \{1\}) \cup (\{1\} \times S_2)$,
the canonical factor inclusion $G_1 \times \{1\} \hookrightarrow G_1 \times G_2$ is undistorted. -/
theorem isUndistortedWRT_inl_prod {S₁ : Set G₁} (hS₁ : Subgroup.closure S₁ = ⊤)
    {S₂ : Set G₂} (hS₂ : Subgroup.closure S₂ = ⊤) :
    (MonoidHom.inl G₁ G₂).range.IsUndistortedWRT
      (closure_rangeRestrict_inl (G₂ := G₂) hS₁) (closure_inl_union_inr hS₁ hS₂) := by
  set H₁ : Subgroup (G₁ × G₂) := (MonoidHom.inl G₁ G₂).range
  set SH : Set H₁ := (MonoidHom.inl G₁ G₂).rangeRestrict '' S₁
  set S : Set (G₁ × G₂) := MonoidHom.inl G₁ G₂ '' S₁ ∪ MonoidHom.inr G₁ G₂ '' S₂
  have hSH : Subgroup.closure SH = ⊤ := closure_rangeRestrict_inl hS₁
  have hS : Subgroup.closure S = ⊤ := closure_inl_union_inr hS₁ hS₂
  let proj : G₁ × G₂ →* H₁ := (MonoidHom.inl G₁ G₂).rangeRestrict.comp (MonoidHom.fst G₁ G₂)
  have hproj_sub : ∀ u : H₁, proj (u : G₁ × G₂) = u := by rintro ⟨_, x, rfl⟩; rfl
  have h_le₁ : ∀ u v : H₁,
      Group.signedWordDist S (u : G₁ × G₂) (v : G₁ × G₂) ≤ Group.signedWordDist SH u v :=
    fun u v ↦ by
    simpa only [one_mul, Subgroup.coe_subtype] using
      H₁.subtype.signedWordDist_apply_le hSH hS (M := 1) (fun w ⟨s₁, hs₁, hw⟩ ↦
        hw ▸ Group.signedWordLength_le_one_of_mem (Or.inl ⟨s₁, hs₁, rfl⟩)) u v
  have h_le₂ : ∀ u v : H₁,
      Group.signedWordDist SH u v ≤ Group.signedWordDist S (u : G₁ × G₂) (v : G₁ × G₂) :=
    fun u v ↦ by
      conv_lhs => rw [← hproj_sub u, ← hproj_sub v]
      simpa only [one_mul] using proj.signedWordDist_apply_le hS hSH (M := 1) (fun z hz ↦ by
        rcases hz with ⟨s₁, hs₁, rfl⟩ | ⟨_, _, rfl⟩
        · exact Group.signedWordLength_le_one_of_mem ⟨s₁, hs₁, rfl⟩
        · simp [proj]) (u : G₁ × G₂) (v : G₁ × G₂)
  let mSH := Group.wordMetricSpace hSH
  let mS := Group.wordMetricSpace hS
  have hiso := @Isometry.of_dist_eq H₁ (G₁ × G₂) mSH.toPseudoMetricSpace mS.toPseudoMetricSpace
    H₁.subtype fun u v ↦ by
      change (Group.signedWordDist S (u : G₁ × G₂) (v : G₁ × G₂) : ℝ) =
        (Group.signedWordDist SH u v : ℝ)
      exact_mod_cast le_antisymm (h_le₁ u v) (h_le₂ u v)
  exact ⟨1, 0, @Isometry.isQuasiIsometricEmbedding H₁ (G₁ × G₂) mSH.toPseudoMetricSpace
    mS.toPseudoMetricSpace H₁.subtype hiso⟩

/-- For finitely generated groups $G_1$ and $G_2$, the canonical factor subgroup
$G_1 \times \{1\}$ (`(MonoidHom.inl G₁ G₂).range`) is undistorted in $G_1 \times G_2$. -/
theorem isUndistorted_inl_prod [Group.FG G₁] [Group.FG G₂] :
    (MonoidHom.inl G₁ G₂).range.IsUndistorted := by
  obtain ⟨S₁, hS₁, hS₁_fin⟩ := Group.fg_iff.mp ‹Group.FG G₁›
  obtain ⟨S₂, hS₂, hS₂_fin⟩ := Group.fg_iff.mp ‹Group.FG G₂›
  exact ⟨MonoidHom.inl G₁ G₂ '' S₁ ∪ MonoidHom.inr G₁ G₂ '' S₂,
    (MonoidHom.inl G₁ G₂).rangeRestrict '' S₁, closure_inl_union_inr hS₁ hS₂,
    closure_rangeRestrict_inl hS₁, (hS₁_fin.image _).union (hS₂_fin.image _), hS₁_fin.image _,
    isUndistortedWRT_inl_prod hS₁ hS₂⟩

end DirectFactor
end Subgroup

/-! ### 4. Affine Dyadic Distortion in $\mathrm{GL}_2(\mathbb{Q})$ -/

namespace Group
section DyadicDistortion

private lemma signedWordLength_map_le_of_image_subset {H G : Type*} [Group H] [Group G] (f : H →* G)
    {P : Set H} (hP : Subgroup.closure P = ⊤) {Q : Set G} (hPQ : f '' P ⊆ Q) (x : H) :
    signedWordLength Q (f x) ≤ signedWordLength P x := by
  obtain ⟨l, hl, hlen, rfl⟩ := exists_list_prod_eq_signedWordLength hP x
  have hl' : ∀ s ∈ l.map f, s ∈ Q ∪ Q⁻¹ := fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    refine (hl t ht).elim (fun h ↦ Or.inl (hPQ ⟨t, h, rfl⟩)) fun h ↦ ?_
    rw [← inv_inv t, map_inv]
    exact Or.inr (Set.inv_mem_inv.mpr (hPQ ⟨t⁻¹, Set.mem_inv.mp h, rfl⟩))
  simpa [f.map_list_prod, hlen] using signedWordLength_prod_le hl'

private def shearMat (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then q else if i = j then 1 else 0

private lemma shearMat_zero : shearMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearMat]

private lemma shearMat_mul (p q : ℚ) : shearMat p * shearMat q = shearMat (p + q) := by
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [shearMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte] <;> ring

private def diagFirstMat (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then 1 else 0

private lemma diagFirstMat_one : diagFirstMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagFirstMat]

private lemma diagFirstMat_mul (p q : ℚ) :
    diagFirstMat p * diagFirstMat q = diagFirstMat (p * q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagFirstMat, Matrix.mul_apply]

private lemma diagFirstMat_conj_shearMat (p q r : ℚ) (hpr : p * r = 1) :
    diagFirstMat p * shearMat q * diagFirstMat r = shearMat (p * q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagFirstMat, shearMat, Matrix.mul_apply, Fin.sum_univ_two, hpr]

/-- The unipotent upper-triangular shear matrix $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
in $\mathrm{GL}_2(\mathbb{Q})$. -/
noncomputable def dyadicShearA : GL (Fin 2) ℚ where
  val := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  val_inv := by
    change shearMat 1 * shearMat (-1) = 1; rw [shearMat_mul, add_neg_cancel, shearMat_zero]
  inv_val := by
    change shearMat (-1) * shearMat 1 = 1; rw [shearMat_mul, neg_add_cancel, shearMat_zero]

/-- Definitional matrix unfolding of `Group.dyadicShearA`. -/
theorem dyadicShearA_def : (dyadicShearA : Matrix (Fin 2) (Fin 2) ℚ) =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0 := rfl

@[simp, grind =] theorem dyadicShearA_apply (i j : Fin 2) :
    (dyadicShearA : Matrix (Fin 2) (Fin 2) ℚ) i j =
      if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0 := rfl

/-- The dyadic scaling matrix $T = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q})$. -/
noncomputable def dyadicScaleT : GL (Fin 2) ℚ where
  val := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2⁻¹ else if i = 1 ∧ j = 1 then 1 else 0
  val_inv := by
    change diagFirstMat 2 * diagFirstMat 2⁻¹ = 1; rw [diagFirstMat_mul]; norm_num [diagFirstMat_one]
  inv_val := by
    change diagFirstMat 2⁻¹ * diagFirstMat 2 = 1; rw [diagFirstMat_mul]; norm_num [diagFirstMat_one]

/-- Definitional matrix unfolding of `Group.dyadicScaleT`. -/
theorem dyadicScaleT_def : (dyadicScaleT : Matrix (Fin 2) (Fin 2) ℚ) =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =] theorem dyadicScaleT_apply (i j : Fin 2) :
    (dyadicScaleT : Matrix (Fin 2) (Fin 2) ℚ) i j =
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0 := rfl

private lemma shearMat_pow (q : ℚ) : ∀ n : ℕ, shearMat q ^ n = shearMat (n * q)
  | 0 => by simp [shearMat_zero]
  | n + 1 => by rw [pow_succ, shearMat_pow q n, shearMat_mul]; push_cast; ring_nf

private lemma diagFirstMat_pow (q : ℚ) : ∀ n : ℕ, diagFirstMat q ^ n = diagFirstMat (q ^ n)
  | 0 => by simp [diagFirstMat_one]
  | n + 1 => by rw [pow_succ, diagFirstMat_pow q n, diagFirstMat_mul, pow_succ]

private lemma dyadicShearA_zpow_val (m : ℤ) :
    ((dyadicShearA ^ m : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = shearMat m := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    change shearMat 1 ^ n = shearMat n; rw [shearMat_pow, mul_one]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    change shearMat (-1) ^ (n + 1) = shearMat (Int.negSucc n)
    rw [shearMat_pow]; congr 1; push_cast; ring

/-- Dyadic conjugation identity $T^n A T^{-n} = A^{2^n}$ in $\mathrm{GL}_2(\mathbb{Q})$ for all
$n \in \mathbb{N}$. -/
theorem dyadicScaleT_pow_conj_dyadicShearA (n : ℕ) :
    dyadicScaleT ^ n * dyadicShearA * (dyadicScaleT ^ n)⁻¹ = dyadicShearA ^ (2 ^ n) := by
  rw [← inv_pow]; apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  change diagFirstMat 2 ^ n * shearMat 1 * diagFirstMat (2⁻¹) ^ n = shearMat 1 ^ (2 ^ n)
  rw [diagFirstMat_pow, diagFirstMat_pow, shearMat_pow, inv_pow,
    diagFirstMat_conj_shearMat _ _ _ (mul_inv_cancel₀ (pow_ne_zero n (by norm_num))),
    Nat.cast_pow, Nat.cast_ofNat]

/-- The affine dyadic subgroup $G = \langle A, T \rangle \le \mathrm{GL}_2(\mathbb{Q})$. -/
noncomputable def dyadicAffineGroup : Subgroup (GL (Fin 2) ℚ) :=
  Subgroup.closure {dyadicShearA, dyadicScaleT}

/-- Definitional unfolding of `Group.dyadicAffineGroup`. -/
theorem dyadicAffineGroup_def :
    dyadicAffineGroup = Subgroup.closure {dyadicShearA, dyadicScaleT} := rfl

/-- Generator $A$ viewed inside `dyadicAffineGroup`. -/
noncomputable def dyadicAffineA : dyadicAffineGroup :=
  ⟨dyadicShearA, Subgroup.subset_closure (Set.mem_insert dyadicShearA _)⟩

/-- Definitional unfolding of `Group.dyadicAffineA`. -/
theorem dyadicAffineA_def :
    dyadicAffineA = ⟨dyadicShearA, Subgroup.subset_closure (Set.mem_insert dyadicShearA _)⟩ := rfl

@[simp, grind =] theorem coe_dyadicAffineA : (dyadicAffineA : GL (Fin 2) ℚ) = dyadicShearA := rfl

/-- Generator $T$ viewed inside `dyadicAffineGroup`. -/
noncomputable def dyadicAffineT : dyadicAffineGroup :=
  ⟨dyadicScaleT, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Definitional unfolding of `Group.dyadicAffineT`. -/
theorem dyadicAffineT_def : dyadicAffineT =
    ⟨dyadicScaleT, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ := rfl

@[simp, grind =] theorem coe_dyadicAffineT : (dyadicAffineT : GL (Fin 2) ℚ) = dyadicScaleT := rfl

/-- The two-element subset $\{A, T\}$ generates `dyadicAffineGroup`. -/
theorem closure_dyadicAffine_eq_top :
    Subgroup.closure ({dyadicAffineA, dyadicAffineT} : Set dyadicAffineGroup) = ⊤ := by
  apply Subgroup.map_injective dyadicAffineGroup.subtype_injective
  have htop : Subgroup.map dyadicAffineGroup.subtype ⊤ = dyadicAffineGroup := by ext x; simp
  rw [MonoidHom.map_closure, htop, Set.image_insert_eq, Set.image_singleton]; rfl

/-- Finitely generated group instance on `dyadicAffineGroup`. -/
instance instFGDyadicAffineGroup : FG dyadicAffineGroup :=
  fg_iff.mpr ⟨{dyadicAffineA, dyadicAffineT}, closure_dyadicAffine_eq_top, by simp⟩

/-- Nontriviality instance on `dyadicAffineGroup`. -/
instance instNontrivialDyadicAffineGroup : Nontrivial dyadicAffineGroup :=
  ⟨⟨dyadicAffineA, 1, fun h ↦ by
    have h01 :=
      congrArg (fun u : dyadicAffineGroup ↦ ((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
    simp at h01⟩⟩

/-- Dyadic conjugation identity $T^n A T^{-n} = A^{2^n}$ inside `dyadicAffineGroup`. -/
theorem dyadicAffineT_pow_conj_dyadicAffineA (n : ℕ) :
    dyadicAffineT ^ n * dyadicAffineA * (dyadicAffineT ^ n)⁻¹ = dyadicAffineA ^ (2 ^ n) :=
  Subtype.ext (by simpa using dyadicScaleT_pow_conj_dyadicShearA n)

/-- The cyclic shear subgroup $H = \langle A \rangle \le G = \langle A, T \rangle$. -/
noncomputable def dyadicShearInAffine : Subgroup dyadicAffineGroup :=
  Subgroup.closure {dyadicAffineA}

/-- Definitional unfolding of `Group.dyadicShearInAffine`. -/
theorem dyadicShearInAffine_def : dyadicShearInAffine = Subgroup.closure {dyadicAffineA} := rfl

/-- Generator $A$ viewed inside `dyadicShearInAffine`. -/
noncomputable def dyadicShearGen : dyadicShearInAffine :=
  ⟨dyadicAffineA, Subgroup.subset_closure (Set.mem_singleton _)⟩

/-- Definitional unfolding of `Group.dyadicShearGen`. -/
theorem dyadicShearGen_def :
    dyadicShearGen = ⟨dyadicAffineA, Subgroup.subset_closure (Set.mem_singleton _)⟩ := rfl

@[simp, grind =] theorem coe_dyadicShearGen :
    (dyadicShearGen : dyadicAffineGroup) = dyadicAffineA := rfl

/-- The singleton $\{A\}$ generates `dyadicShearInAffine`. -/
theorem closure_dyadicShearGen_eq_top :
    Subgroup.closure ({dyadicShearGen} : Set dyadicShearInAffine) = ⊤ := by
  apply Subgroup.map_injective dyadicShearInAffine.subtype_injective
  have htop : Subgroup.map dyadicShearInAffine.subtype ⊤ = dyadicShearInAffine := by ext x; simp
  rw [MonoidHom.map_closure, htop, Set.image_singleton]; rfl

/-- Finitely generated group instance on `dyadicShearInAffine`. -/
instance instFGDyadicShearInAffine : FG dyadicShearInAffine :=
  fg_iff.mpr ⟨{dyadicShearGen}, closure_dyadicShearGen_eq_top, Set.finite_singleton _⟩

/-- Nontriviality instance on `dyadicShearInAffine`. -/
instance instNontrivialDyadicShearInAffine : Nontrivial dyadicShearInAffine :=
  ⟨⟨dyadicShearGen, 1, fun h ↦ by
    have h01 := congrArg (fun u : dyadicShearInAffine ↦
      (((u : dyadicAffineGroup) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
    simp at h01⟩⟩

private lemma prod_signed_dyadicShearA :
    ∀ {l : List (GL (Fin 2) ℚ)}, (∀ s ∈ l, s ∈ ({dyadicShearA} : Set (GL (Fin 2) ℚ)) ∪
        ({dyadicShearA} : Set (GL (Fin 2) ℚ))⁻¹) →
      ∃ k : ℤ, k.natAbs ≤ l.length ∧ (l.prod : Matrix (Fin 2) (Fin 2) ℚ) = shearMat k
  | [], _ => ⟨0, le_rfl, by simp [shearMat_zero]⟩
  | s :: l, hl => by
    obtain ⟨k, hklen, hkp⟩ := prod_signed_dyadicShearA (fun t ht ↦ hl t (List.mem_cons_of_mem s ht))
    rcases hl s List.mem_cons_self with hsA | hsInv
    · rw [Set.mem_singleton_iff.mp hsA]
      refine ⟨1 + k, (Int.natAbs_add_le 1 k).trans
        (by simpa [Nat.add_comm] using Nat.succ_le_succ hklen), ?_⟩
      rw [List.prod_cons, Units.val_mul, hkp]; change shearMat 1 * shearMat k = shearMat ↑(1 + k)
      rw [shearMat_mul, Int.cast_add, Int.cast_one]
    · rw [inv_eq_iff_eq_inv.mp (Set.mem_singleton_iff.mp (Set.mem_inv.mp hsInv))]
      refine ⟨-1 + k, (Int.natAbs_add_le (-1) k).trans
        (by simpa [Nat.add_comm] using Nat.succ_le_succ hklen), ?_⟩
      rw [List.prod_cons, Units.val_mul, hkp]
      change shearMat (-1) * shearMat k = shearMat ↑(-1 + k)
      rw [shearMat_mul, Int.cast_add, Int.cast_neg, Int.cast_one]

private lemma natAbs_le_signedWordLength_dyadicShearA_zpow (m : ℤ) :
    m.natAbs ≤ signedWordLength {dyadicShearA} (dyadicShearA ^ m) := by
  have hA : dyadicShearA ∈ Subgroup.closure ({dyadicShearA} : Set (GL (Fin 2) ℚ)) :=
    Subgroup.subset_closure (Set.mem_singleton _)
  obtain ⟨l, hl, hlen, hp⟩ := exists_list_prod_of_mem_closure (zpow_mem hA m)
  obtain ⟨k, hklen, hkp⟩ := prod_signed_dyadicShearA hl
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1)
    (hkp.symm.trans ((congrArg Units.val hp).trans (dyadicShearA_zpow_val m)))
  have hkm : k = m := by simpa [shearMat] using h01
  subst hkm; exact hklen.trans_eq hlen

/-- Exact word length $|A^m|_{\{A\}} = |m|$ inside `dyadicShearInAffine` for $m \in \mathbb{Z}$. -/
theorem signedWordLength_dyadicShearGen_zpow (m : ℤ) :
    signedWordLength {dyadicShearGen} (dyadicShearGen ^ m) = m.natAbs := by
  have hle1 := signedWordLength_le_one_of_mem (Set.mem_singleton dyadicShearGen)
  refine le_antisymm
    ((signedWordLength_zpow_le closure_dyadicShearGen_eq_top dyadicShearGen m).trans
    (by simpa using Nat.mul_le_mul_left m.natAbs hle1)) ?_
  let φ : dyadicShearInAffine →* GL (Fin 2) ℚ :=
    dyadicAffineGroup.subtype.comp dyadicShearInAffine.subtype
  have hle := signedWordLength_map_le_of_image_subset φ closure_dyadicShearGen_eq_top
    (Q := {dyadicShearA}) (by simp [φ]) (dyadicShearGen ^ m)
  rw [show φ (dyadicShearGen ^ m) = dyadicShearA ^ m by simp [φ, map_zpow]] at hle
  exact (natAbs_le_signedWordLength_dyadicShearA_zpow m).trans hle

/-- Word length $|A^m|_{\{A\}} = |m|$ in $\mathrm{GL}_2(\mathbb{Q})$ for $m \in \mathbb{Z}$. -/
theorem signedWordLength_dyadicShearA_zpow (m : ℤ) :
    signedWordLength {dyadicShearA} (dyadicShearA ^ m) = m.natAbs := by
  refine le_antisymm ?_ (natAbs_le_signedWordLength_dyadicShearA_zpow m)
  let φ : dyadicShearInAffine →* GL (Fin 2) ℚ :=
    dyadicAffineGroup.subtype.comp dyadicShearInAffine.subtype
  have hle := signedWordLength_map_le_of_image_subset φ closure_dyadicShearGen_eq_top
    (Q := {dyadicShearA}) (by simp [φ]) (dyadicShearGen ^ m)
  rwa [show φ (dyadicShearGen ^ m) = dyadicShearA ^ m by simp [φ, map_zpow],
    signedWordLength_dyadicShearGen_zpow] at hle

/-- Exact word length $|A^{2^n}|_{\{A\}} = 2^n$ in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem signedWordLength_dyadicShearA_two_pow (n : ℕ) :
    signedWordLength {dyadicShearA} (dyadicShearA ^ (2 ^ n)) = 2 ^ n := by
  simpa only [zpow_natCast, Int.natAbs_natCast] using signedWordLength_dyadicShearA_zpow (2 ^ n : ℕ)

/-- Exact word length $|A^{2^n}|_{\{A\}} = 2^n$ inside `dyadicShearInAffine`. -/
theorem signedWordLength_dyadicShearGen_two_pow (n : ℕ) :
    signedWordLength {dyadicShearGen} (dyadicShearGen ^ (2 ^ n)) = 2 ^ n := by
  simpa only [zpow_natCast, Int.natAbs_natCast] using
    signedWordLength_dyadicShearGen_zpow (2 ^ n : ℕ)

/-- Shortcut $|A^{2^n}|_{\{A, T\}} \le 2n + 1$ inside `dyadicAffineGroup` for $n \in \mathbb{N}$. -/
theorem signedWordLength_dyadicAffineA_two_pow_le (n : ℕ) :
    signedWordLength {dyadicAffineA, dyadicAffineT} (dyadicAffineA ^ (2 ^ n)) ≤ 2 * n + 1 := by
  have hG := closure_dyadicAffine_eq_top
  rw [← dyadicAffineT_pow_conj_dyadicAffineA n]
  have h1 := signedWordLength_mul_le hG (dyadicAffineT ^ n * dyadicAffineA) ((dyadicAffineT ^ n)⁻¹)
  have h2 := signedWordLength_mul_le hG (dyadicAffineT ^ n) dyadicAffineA
  rw [signedWordLength_inv] at h1
  have hTn : signedWordLength {dyadicAffineA, dyadicAffineT} (dyadicAffineT ^ n) ≤ n :=
    (signedWordLength_pow_le hG dyadicAffineT n).trans (by
      simpa using Nat.mul_le_mul_left n
        (signedWordLength_le_one_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hA1 := signedWordLength_le_one_of_mem (Set.mem_insert dyadicAffineA {dyadicAffineT})
  omega

/-- Bound $|A^{2^n}|_{\{A, T\}} \le 2n + 1$ in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem signedWordLength_dyadicShearA_two_pow_le (n : ℕ) :
    signedWordLength {dyadicShearA, dyadicScaleT} (dyadicShearA ^ (2 ^ n)) ≤ 2 * n + 1 := by
  have hle := signedWordLength_map_le_of_image_subset dyadicAffineGroup.subtype
    closure_dyadicAffine_eq_top (Q := {dyadicShearA, dyadicScaleT}) (by simp)
    (dyadicAffineA ^ (2 ^ n))
  rw [show dyadicAffineGroup.subtype (dyadicAffineA ^ (2 ^ n)) = dyadicShearA ^ (2 ^ n) by
    simp [map_pow]] at hle
  exact hle.trans (signedWordLength_dyadicAffineA_two_pow_le n)

private lemma sq_le_two_pow_succ : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := sq_le_two_pow_succ n; have hlin := n.lt_two_pow_self
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_succ _ (n + 1), pow_succ _ n]; omega

/-- The shear subgroup $H = \langle A \rangle$ is not undistorted in $G = \langle A, T \rangle$. -/
theorem not_isUndistorted_dyadicShearInAffine : ¬ dyadicShearInAffine.IsUndistorted := by
  intro hu
  obtain ⟨L, C, hqie⟩ := hu.isUndistortedWRT (Set.finite_singleton _) closure_dyadicShearGen_eq_top
    (by simp) closure_dyadicAffine_eq_top
  rw [@Metric.isQuasiIsometricEmbedding_iff dyadicShearInAffine dyadicAffineGroup
    (wordMetricSpace closure_dyadicShearGen_eq_top).toPseudoMetricSpace
    (wordMetricSpace closure_dyadicAffine_eq_top).toPseudoMetricSpace] at hqie
  obtain ⟨hL1, hC0, hdist⟩ := hqie
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n ≤ L * (2 * (n : ℝ) + 1 + C) := fun n ↦ by
    have hlo := (hdist 1 (dyadicShearGen ^ (2 ^ n))).1
    change L⁻¹ * (signedWordDist {dyadicShearGen} 1 (dyadicShearGen ^ (2 ^ n)) : ℝ) - C ≤
      (signedWordDist {dyadicAffineA, dyadicAffineT} (dyadicShearInAffine.subtype 1)
        (dyadicShearInAffine.subtype (dyadicShearGen ^ (2 ^ n))) : ℝ) at hlo
    simp only [signedWordDist_one_left, signedWordLength_dyadicShearGen_two_pow, Nat.cast_pow,
      Nat.cast_ofNat,
      map_one, map_pow, Subgroup.coe_subtype, coe_dyadicShearGen] at hlo
    have hdG : (signedWordLength {dyadicAffineA, dyadicAffineT} (dyadicAffineA ^ (2 ^ n)) : ℝ) ≤
        2 * (n : ℝ) + 1 := by exact_mod_cast signedWordLength_dyadicAffineA_two_pow_le n
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * (2 : ℝ) ^ n ≤ 2 * n + 1 + C by linarith)
      hLpos.le
    rwa [mul_inv_cancel_left₀ hLpos.ne'] at hmul
  let K : ℝ := 4 * L + 2 * L * (1 + C)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 K)
  have hn1 : (1 : ℝ) < n := (le_max_left 1 K).trans_lt hn
  have hnK : K < n := (le_max_right 1 K).trans_lt hn
  have hsq_le : (n : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ n := by
    have hcast : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast sq_le_two_pow_succ n
    simpa [pow_succ, mul_comm] using hcast
  have h1C_le : 2 * L * (1 + C) ≤ 2 * L * (1 + C) * (n : ℝ) :=
    le_mul_of_one_le_right (by positivity) hn1.le
  have hK_lt : K * (n : ℝ) < (n : ℝ) ^ 2 := by
    simpa [sq] using mul_lt_mul_of_pos_right hnK (zero_lt_one.trans hn1)
  linarith [hbound n]

/-- For every choice of finite generating sets $S_H \subseteq H = \langle A \rangle$ and
$S \subseteq G = \langle A, T \rangle$, $H$ fails to be undistorted in $G$ with respect to $S_H$
and $S$. -/
theorem not_isUndistortedWRT_dyadicShearInAffine
    {S_H : Set dyadicShearInAffine} (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    {S : Set dyadicAffineGroup} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ¬ dyadicShearInAffine.IsUndistortedWRT hSH hS := fun h ↦
  not_isUndistorted_dyadicShearInAffine ⟨S, S_H, hS, hSH, hS_fin, hSH_fin, h⟩

end DyadicDistortion
end Group
