module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

/-!
# Dead Ends, Almost Dead Ends, Saddle Elements, and Warshall Promotion

This module develops dead ends, almost dead ends, saddle elements, deep pockets, rough-isometry
transfer, Warshall's promotion lemma, and direct-product criteria for word metrics:
- **Length predicates & witnesses**: `Group.IsDeadEnd`, `Group.IsAlmostDeadEnd`,
  `Group.IsSaddleElement`, `Group.HasDeepPockets`, `Group.HasAlmostDeepPockets`, finite-group
  deep pockets, and witnesses on `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.
- **Rough-isometry transfer**: preservation of almost dead ends and `Group.HasAlmostDeepPockets`
  along $(1, K)$-quasi-isometries (`Group.IsAlmostDeadEnd.of_isQuasiIsometry`,
  `Group.HasAlmostDeepPockets.of_isQuasiIsometry`) and `Group.WithWordDist` specializations.
- **Warshall promotion**: `Metric.exists_max_closedBall_of_lt_add` and word-metric corollary
  `Group.exists_isDeadEnd_of_isAlmostDeadEnd`.
- **Direct products**: `Group.prodStdGenSet`, `Group.prodCubeGenSet`, exact word-length formulas,
  `Group.hasDeepPockets_prodCubeGenSet`, and `Group.not_hasDeepPockets_prodStdGenSet`.

## Main declarations

- `Group.IsDeadEnd`, `Group.IsAlmostDeadEnd`, `Group.IsSaddleElement`, `Group.HasDeepPockets`,
  `Group.HasAlmostDeepPockets`, `Group.isDeadEnd_iff_isAlmostDeadEnd_zero`,
  `Group.exists_isDeadEnd_of_finite`, `Group.hasDeepPockets_of_finite`.
- `Group.wordLength_intSymmetricGenSet`, `Group.not_isDeadEnd_intSymmetricGenSet`,
  `Group.not_hasAlmostDeepPockets_intSymmetricGenSet`,
  `Group.not_hasDeepPockets_intSymmetricGenSet`, `Group.isSaddleElement_intSymmetricGenSet_one`,
  `Group.not_isSaddleElement_intSymmetricGenSet`, `Group.hasDeepPockets_zmodTwo`,
  `Group.isDeadEnd_zmodTwo_ofAdd_one`, `Group.not_isDeadEnd_zmodTwo_one`.
- `Group.IsAlmostDeadEnd.of_isQuasiIsometry_of_map_one`, `Group.IsAlmostDeadEnd.of_isQuasiIsometry`,
  `Group.HasAlmostDeepPockets.of_isQuasiIsometry`,
  `Group.IsAlmostDeadEnd.to_wordLength_of_isQuasiIsometry_of_map_one`,
  `Group.HasAlmostDeepPockets.to_wordLength_of_isQuasiIsometry`.
- `Metric.exists_max_closedBall_of_lt_add`, `Group.exists_isDeadEnd_of_isAlmostDeadEnd`.
- `Group.prodStdGenSet`, `Group.prodCubeGenSet`, `Group.wordLength_prodStdGenSet`,
  `Group.wordLength_prodCubeGenSet`, `Group.exists_wordLength_eq`,
  `Group.le_wordLength_of_isDeadEnd`, `Group.hasDeepPockets_prodCubeGenSet`,
  `Group.not_hasDeepPockets_prodStdGenSet`.

## References

* Pierre Alderic Bagnoud, Corentin Bodart, *Dead ends and rationality of complete growth
  series*, arXiv:2210.07868 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Group

section LengthPredicates

variable {G : Type*} [Mul G]

/-- An element $g \in G$ is a dead end of depth at least $D$ with respect to `len` if
$\mathrm{len}(g h) \le \mathrm{len}(g)$ for every $h \in G$ with $\mathrm{len}(h) \le D$. -/
def IsDeadEnd (len : G → ℝ) (D : ℝ) (g : G) : Prop :=
  ∀ h : G, len h ≤ D → len (g * h) ≤ len g

lemma isDeadEnd_def (len : G → ℝ) (D : ℝ) (g : G) :
    IsDeadEnd len D g = (∀ h : G, len h ≤ D → len (g * h) ≤ len g) := rfl

@[simp, grind =] lemma isDeadEnd_iff {len : G → ℝ} {D : ℝ} {g : G} :
    IsDeadEnd len D g ↔ ∀ h : G, len h ≤ D → len (g * h) ≤ len g := Iff.rfl

/-- An element $g \in G$ is an almost dead end of depth at least $D$ and margin $M$ with respect
to `len` if $\mathrm{len}(g h) \le \mathrm{len}(g) + M$ for every $h \in G$ with
$\mathrm{len}(h) \le D$. -/
def IsAlmostDeadEnd (len : G → ℝ) (D M : ℝ) (g : G) : Prop :=
  ∀ h : G, len h ≤ D → len (g * h) ≤ len g + M

lemma isAlmostDeadEnd_def (len : G → ℝ) (D M : ℝ) (g : G) :
    IsAlmostDeadEnd len D M g = (∀ h : G, len h ≤ D → len (g * h) ≤ len g + M) := rfl

@[simp, grind =] lemma isAlmostDeadEnd_iff {len : G → ℝ} {D M : ℝ} {g : G} :
    IsAlmostDeadEnd len D M g ↔ ∀ h : G, len h ≤ D → len (g * h) ≤ len g + M := Iff.rfl

/-- A pair $(G, \mathrm{len})$ has deep pockets if it admits dead ends of arbitrarily large
depths. -/
def HasDeepPockets (len : G → ℝ) : Prop := ∀ D : ℝ, ∃ g : G, IsDeadEnd len D g

lemma hasDeepPockets_def (len : G → ℝ) :
    HasDeepPockets len = (∀ D : ℝ, ∃ g : G, IsDeadEnd len D g) := rfl

@[simp, grind =] lemma hasDeepPockets_iff {len : G → ℝ} :
    HasDeepPockets len ↔ ∀ D : ℝ, ∃ g : G, IsDeadEnd len D g := Iff.rfl

/-- A pair $(G, \mathrm{len})$ has almost deep pockets of margin $M$ if it admits almost dead ends
of margin $M$ of arbitrarily large depths. -/
def HasAlmostDeepPockets (len : G → ℝ) (M : ℝ) : Prop :=
  ∀ D : ℝ, ∃ g : G, IsAlmostDeadEnd len D M g

lemma hasAlmostDeepPockets_def (len : G → ℝ) (M : ℝ) :
    HasAlmostDeepPockets len M = (∀ D : ℝ, ∃ g : G, IsAlmostDeadEnd len D M g) := rfl

@[simp, grind =] lemma hasAlmostDeepPockets_iff {len : G → ℝ} {M : ℝ} :
    HasAlmostDeepPockets len M ↔ ∀ D : ℝ, ∃ g : G, IsAlmostDeadEnd len D M g := Iff.rfl

/-- Dead ends are precisely almost dead ends of margin $0$. -/
theorem isDeadEnd_iff_isAlmostDeadEnd_zero {len : G → ℝ} {D : ℝ} {g : G} :
    IsDeadEnd len D g ↔ IsAlmostDeadEnd len D 0 g := by simp [add_zero]

/-- Any dead end is an almost dead end of any nonnegative margin $M \ge 0$. -/
lemma IsDeadEnd.isAlmostDeadEnd {len : G → ℝ} {D M : ℝ} {g : G}
    (hg : IsDeadEnd len D g) (hM : 0 ≤ M) : IsAlmostDeadEnd len D M g :=
  fun h hh ↦ (hg h hh).trans (le_add_of_nonneg_right hM)

/-- Monotonicity of `Group.IsDeadEnd` in the depth $D$. -/
lemma IsDeadEnd.mono {len : G → ℝ} {D D' : ℝ} {g : G}
    (hg : IsDeadEnd len D g) (hD : D' ≤ D) : IsDeadEnd len D' g :=
  fun h hh ↦ hg h (hh.trans hD)

/-- Monotonicity of `Group.IsAlmostDeadEnd` in the depth $D$ and margin $M$. -/
lemma IsAlmostDeadEnd.mono {len : G → ℝ} {D D' M M' : ℝ} {g : G}
    (hg : IsAlmostDeadEnd len D M g) (hD : D' ≤ D) (hM : M ≤ M') :
    IsAlmostDeadEnd len D' M' g :=
  fun h hh ↦ (hg h (hh.trans hD)).trans (add_le_add_right hM _)

/-- Deep pockets imply almost deep pockets for any nonnegative margin $M \ge 0$. -/
theorem HasDeepPockets.hasAlmostDeepPockets {len : G → ℝ} {M : ℝ}
    (h : HasDeepPockets len) (hM : 0 ≤ M) : HasAlmostDeepPockets len M := fun D ↦
  let ⟨g, hg⟩ := h D; ⟨g, hg.isAlmostDeadEnd hM⟩

/-- Monotonicity of `Group.HasAlmostDeepPockets` in the margin $M$. -/
lemma HasAlmostDeepPockets.mono {len : G → ℝ} {M M' : ℝ}
    (h : HasAlmostDeepPockets len M) (hM : M ≤ M') : HasAlmostDeepPockets len M' := fun D ↦
  let ⟨g, hg⟩ := h D; ⟨g, hg.mono le_rfl hM⟩

/-- An element attaining the global maximum of `len` is a dead end of every depth. -/
lemma isDeadEnd_of_forall_le {len : G → ℝ} {g : G} (hmax : ∀ x : G, len x ≤ len g)
    (D : ℝ) : IsDeadEnd len D g := fun h _ ↦ hmax (g * h)

/-- Every nonempty finite magma admits an element that is a dead end of every depth for any
real-valued length function. -/
theorem exists_isDeadEnd_of_finite [Finite G] [Nonempty G] (len : G → ℝ) :
    ∃ g : G, ∀ D : ℝ, IsDeadEnd len D g :=
  let ⟨g, hg⟩ := Finite.exists_max len; ⟨g, isDeadEnd_of_forall_le hg⟩

/-- Every nonempty finite magma has deep pockets with respect to any real-valued length
function. -/
theorem hasDeepPockets_of_finite [Finite G] [Nonempty G] (len : G → ℝ) : HasDeepPockets len :=
  let ⟨g, hg⟩ := exists_isDeadEnd_of_finite len; fun D ↦ ⟨g, hg D⟩

end LengthPredicates

section SaddlePredicate

variable {G : Type*} [Group G]

/-- An element $g \in G$ is a saddle element of depth at least $D$ with respect to `len` if
$\mathrm{len}(g h) = \mathrm{len}(g h^{-1})$ for every $h \in G$ with $\mathrm{len}(h) \le D$. -/
def IsSaddleElement (len : G → ℝ) (D : ℝ) (g : G) : Prop :=
  ∀ h : G, len h ≤ D → len (g * h) = len (g * h⁻¹)

lemma isSaddleElement_def (len : G → ℝ) (D : ℝ) (g : G) :
    IsSaddleElement len D g = (∀ h : G, len h ≤ D → len (g * h) = len (g * h⁻¹)) := rfl

@[simp, grind =] lemma isSaddleElement_iff {len : G → ℝ} {D : ℝ} {g : G} :
    IsSaddleElement len D g ↔ ∀ h : G, len h ≤ D → len (g * h) = len (g * h⁻¹) := Iff.rfl

/-- Monotonicity of `Group.IsSaddleElement` in the depth $D$. -/
lemma IsSaddleElement.mono {len : G → ℝ} {D D' : ℝ} {g : G}
    (hg : IsSaddleElement len D g) (hD : D' ≤ D) : IsSaddleElement len D' g :=
  fun h hh ↦ hg h (hh.trans hD)

/-- For any inversion-invariant length function, the identity element is a saddle element of every
depth. -/
lemma isSaddleElement_one_of_inv_eq {len : G → ℝ} (hinv : ∀ h : G, len h⁻¹ = len h)
    (D : ℝ) : IsSaddleElement len D 1 := fun h _ ↦ by simp [hinv h]

end SaddlePredicate

section Witnesses

/-- Word length on `Multiplicative ℤ` with respect to `Group.intSymmetricGenSet` equals the
absolute value `|toAdd x|`. -/
theorem wordLength_intSymmetricGenSet (x : Multiplicative ℤ) :
    wordLength intSymmetricGenSet x = (Multiplicative.toAdd x).natAbs := by
  apply le_antisymm
  · have hmem : ∀ s ∈ intSymmetricGenSet, ∀ n : ℕ,
        Multiplicative.ofAdd (n • Multiplicative.toAdd s) ∈ symmUnit intSymmetricGenSet ^ n :=
      fun s hs n ↦ (Multiplicative.toAdd.injective (by simp) :
        s ^ n = Multiplicative.ofAdd (n • Multiplicative.toAdd s)) ▸
        Set.pow_mem_pow (subset_symmUnit _ hs)
    rcases Int.natAbs_eq (Multiplicative.toAdd x) with hpos | hneg
    · have h1 := hmem (Multiplicative.ofAdd 1) (mem_intSymmetricGenSet.mpr (Or.inl rfl))
        (Multiplicative.toAdd x).natAbs
      rw [toAdd_ofAdd, nsmul_eq_mul, mul_one, ← hpos, ofAdd_toAdd] at h1
      exact wordLength_le_of_mem_symmUnit_pow h1
    · have h1 := hmem (Multiplicative.ofAdd (-1)) (mem_intSymmetricGenSet.mpr (Or.inr rfl))
        (Multiplicative.toAdd x).natAbs
      rw [toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, ← hneg, ofAdd_toAdd] at h1
      exact wordLength_le_of_mem_symmUnit_pow h1
  · have hx_cl : x ∈ Submonoid.closure (symmUnit intSymmetricGenSet) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hx_cl
    have hbound : ∀ u : List (Multiplicative ℤ),
        (∀ a ∈ u, a ∈ symmUnit intSymmetricGenSet) →
          (Multiplicative.toAdd u.prod).natAbs ≤ u.length := by
      intro u hu; induction u with
      | nil => simp
      | cons a u ih =>
        have ha : (Multiplicative.toAdd a).natAbs ≤ 1 := by
          have ha_symm := hu a List.mem_cons_self
          rw [symmUnit_def, isSymmetricGeneratingSet_intSymmetricGenSet.inv_eq,
            Set.union_self] at ha_symm
          rcases ha_symm with hA | rfl
          · rcases mem_intSymmetricGenSet.mp hA with rfl | rfl <;> simp
          · simp
        rw [List.prod_cons, toAdd_mul, List.length_cons, Nat.add_comm u.length 1]
        exact (Int.natAbs_add_le _ _).trans
          (Nat.add_le_add ha (ih fun b hb ↦ hu b (List.mem_cons_of_mem a hb)))
    simpa only [hw.2, hlen, wordLength_def] using hbound w hw.1

/-- Negative witness: `Multiplicative ℤ` with `Group.intSymmetricGenSet` has no dead end of
depth $D \ge 1$. -/
theorem not_isDeadEnd_intSymmetricGenSet {D : ℝ} (hD : 1 ≤ D) (g : Multiplicative ℤ) :
    ¬ IsDeadEnd (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) D g := by
  intro hg
  let sgn : ℤ := if 0 ≤ Multiplicative.toAdd g then 1 else -1
  have hstep := hg (Multiplicative.ofAdd sgn)
    (by simp [wordLength_intSymmetricGenSet, sgn]; split_ifs <;> simp [hD])
  simp only [wordLength_intSymmetricGenSet, toAdd_mul, toAdd_ofAdd, sgn] at hstep
  split_ifs at hstep <;> norm_cast at hstep <;> omega

/-- Negative witness: `Multiplicative ℤ` with `Group.intSymmetricGenSet` does not have almost
deep pockets for any margin $M \in \mathbb{R}$. -/
theorem not_hasAlmostDeepPockets_intSymmetricGenSet (M : ℝ) :
    ¬ HasAlmostDeepPockets (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) M := by
  intro h
  set n : ℕ := Nat.floor (max M 0) + 1
  obtain ⟨g, hg⟩ := h (n : ℝ)
  have hn_gt : M < (n : ℝ) :=
    (le_max_left M 0).trans_lt (by simpa [n] using Nat.lt_floor_add_one (max M 0))
  let sgn : ℤ := if 0 ≤ Multiplicative.toAdd g then n else -n
  have hstep := hg (Multiplicative.ofAdd sgn)
    (by simp [wordLength_intSymmetricGenSet, sgn]; split_ifs <;> simp)
  simp only [wordLength_intSymmetricGenSet, toAdd_mul, toAdd_ofAdd, sgn] at hstep
  have hsum : ((Multiplicative.toAdd g +
      if 0 ≤ Multiplicative.toAdd g then (n : ℤ) else -(n : ℤ)).natAbs : ℝ) =
      ((Multiplicative.toAdd g).natAbs : ℝ) + (n : ℝ) := by
    split_ifs <;> exact_mod_cast (by omega : _ = (Multiplicative.toAdd g).natAbs + n)
  linarith

/-- Negative witness: `Multiplicative ℤ` with `Group.intSymmetricGenSet` does not have deep
pockets. -/
theorem not_hasDeepPockets_intSymmetricGenSet :
    ¬ HasDeepPockets (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) := fun h ↦
  not_hasAlmostDeepPockets_intSymmetricGenSet 0 (h.hasAlmostDeepPockets le_rfl)

/-- Positive witness: `1 : Multiplicative ℤ` is a saddle element of every depth for
`Group.intSymmetricGenSet`. -/
theorem isSaddleElement_intSymmetricGenSet_one (D : ℝ) :
    IsSaddleElement (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) D 1 :=
  isSaddleElement_one_of_inv_eq (fun h ↦ by simp) D

/-- Negative witness: no non-identity element of `Multiplicative ℤ` is a saddle element of depth
$D \ge 1$ for `Group.intSymmetricGenSet`. -/
theorem not_isSaddleElement_intSymmetricGenSet {D : ℝ} (hD : 1 ≤ D)
    {g : Multiplicative ℤ} (hg : g ≠ 1) :
    ¬ IsSaddleElement (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) D g := by
  intro hsad
  have heq := hsad (Multiplicative.ofAdd 1) (by simp [wordLength_intSymmetricGenSet, hD])
  simp only [wordLength_intSymmetricGenSet, toAdd_mul, toAdd_inv, toAdd_ofAdd] at heq
  have hnat : (Multiplicative.toAdd g + 1).natAbs = (Multiplicative.toAdd g + -1).natAbs := by
    exact_mod_cast heq
  exact hg (Multiplicative.toAdd.injective (by simpa using (by omega : Multiplicative.toAdd g = 0)))

/-- Positive witness: `Multiplicative ℤ` with `Group.intSymmetricGenSet` satisfies
`IsAlmostDeadEnd` at depth $D$ and margin $\max(D, 0)$ for every element. -/
theorem isAlmostDeadEnd_intSymmetricGenSet (D : ℝ) (g : Multiplicative ℤ) :
    IsAlmostDeadEnd (fun x ↦ (wordLength intSymmetricGenSet x : ℝ)) D (max D 0) g := by
  intro h hh
  have hmul : (wordLength intSymmetricGenSet (g * h) : ℝ) ≤
      (wordLength intSymmetricGenSet g : ℝ) + (wordLength intSymmetricGenSet h : ℝ) := by
    exact_mod_cast wordLength_mul_le isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top g h
  exact hmul.trans (add_le_add_right (hh.trans (le_max_left D 0)) _)

private lemma wordLength_zmodTwo_ofAdd_one :
    wordLength (Set.univ : Set (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1) = 1 := by
  apply le_antisymm (wordLength_le_one_of_mem (Set.mem_univ _))
  by_contra! hlt
  have h0 : wordLength (Set.univ : Set (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1) = 0 :=
    Nat.lt_one_iff.mp hlt
  have heq := (wordLength_eq_zero_iff
    (Subgroup.closure_univ (G := Multiplicative (ZMod 2)) ▸ Subgroup.mem_top _)).mp h0
  exact one_ne_zero (Multiplicative.ofAdd.injective (heq.trans ofAdd_zero.symm))

/-- Positive witness: the nontrivial finite group `Multiplicative (ZMod 2)` with `Set.univ` has
deep pockets. -/
theorem hasDeepPockets_zmodTwo :
    HasDeepPockets (fun x : Multiplicative (ZMod 2) ↦ (wordLength Set.univ x : ℝ)) :=
  hasDeepPockets_of_finite _

/-- Positive witness: `Multiplicative.ofAdd 1` in `Multiplicative (ZMod 2)` is a dead end of every
depth with respect to `Set.univ`. -/
theorem isDeadEnd_zmodTwo_ofAdd_one (D : ℝ) :
    IsDeadEnd (fun x : Multiplicative (ZMod 2) ↦ (wordLength Set.univ x : ℝ)) D
      (Multiplicative.ofAdd 1) := by
  refine isDeadEnd_of_forall_le (fun x ↦ ?_) D
  have hx : wordLength (Set.univ : Set (Multiplicative (ZMod 2))) x ≤ 1 :=
    wordLength_le_one_of_mem (G := Multiplicative (ZMod 2)) (Set.mem_univ x)
  exact_mod_cast hx.trans_eq wordLength_zmodTwo_ofAdd_one.symm

/-- Negative witness: `1` in `Multiplicative (ZMod 2)` is not a dead end of depth $D \ge 1$ with
respect to `Set.univ`. -/
theorem not_isDeadEnd_zmodTwo_one {D : ℝ} (hD : 1 ≤ D) :
    ¬ IsDeadEnd (fun x : Multiplicative (ZMod 2) ↦ (wordLength Set.univ x : ℝ)) D 1 := by
  intro h
  have hstep := h (Multiplicative.ofAdd 1)
    (by simp [wordLength_zmodTwo_ofAdd_one]; simpa using hD)
  dsimp only at hstep
  rw [one_mul, wordLength_one, wordLength_zmodTwo_ofAdd_one] at hstep
  norm_num at hstep

end Witnesses

section RoughIsometry

variable {G H : Type*} [Group G] [PseudoMetricSpace G] [Group H] [PseudoMetricSpace H]

/-- Rough-isometry preservation of almost dead ends when $f(1) = 1$: if $f : G \to H$ is a
$(1, K)$-quasi-isometry between groups with left-invariant pseudometrics satisfying $f(1) = 1$,
and $g \in G$ is an almost dead end of depth $D$ and margin $M$, then $f(g)$ is an almost dead
end of depth $D - 2K$ and margin $M + 3K$. -/
theorem IsAlmostDeadEnd.of_isQuasiIsometry_of_map_one
    (hG : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    (hH : ∀ a b c : H, dist (a * b) (a * c) = dist b c)
    {K D M : ℝ} {f : G → H} (hf : Metric.IsQuasiIsometry 1 K f) (hf1 : f 1 = 1) {g : G}
    (hg : IsAlmostDeadEnd (fun x : G ↦ dist (1 : G) x) D M g) :
    IsAlmostDeadEnd (fun y : H ↦ dist (1 : H) y) (D - 2 * K) (M + 3 * K) (f g) := by
  intro h hh
  obtain ⟨x, hx⟩ := hf.exists_dist_le (f g * h)
  have hdist_gh : dist (f g) (f g * h) ≤ D - 2 * K := by
    calc dist (f g) (f g * h) = dist (f g * 1) (f g * h) := by rw [mul_one]
      _ = dist (1 : H) h := hH (f g) 1 h
      _ ≤ D - 2 * K := hh
  have hdist_gx : dist g x ≤ D := by
    have hlo := hf.isQuasiIsometricEmbedding.le_dist g x
    rw [inv_one, one_mul] at hlo
    have htri := dist_triangle (f g) (f g * h) (f x)
    rw [dist_comm (f g * h) (f x)] at htri; linarith
  have hstep : dist (1 : G) x ≤ dist (1 : G) g + M := by
    have hinv : dist (1 : G) (g⁻¹ * x) ≤ D := by
      calc dist (1 : G) (g⁻¹ * x) = dist (g * 1) (g * (g⁻¹ * x)) := (hG g 1 (g⁻¹ * x)).symm
        _ = dist g x := by rw [mul_one, mul_inv_cancel_left]
        _ ≤ D := hdist_gx
    simpa [mul_inv_cancel_left] using hg (g⁻¹ * x) hinv
  have h1x : dist (f 1) (f x) ≤ dist 1 x + K := by
    simpa only [one_mul] using hf.isQuasiIsometricEmbedding.dist_le 1 x
  have h1g : dist 1 g ≤ dist (f 1) (f g) + K := by
    have hlo := hf.isQuasiIsometricEmbedding.le_dist 1 g
    rw [inv_one, one_mul] at hlo; linarith
  have htri_H := dist_triangle (1 : H) (f x) (f g * h)
  rw [hf1] at h1x h1g; linarith

/-- Rough-isometry preservation of almost dead ends: if $f : G \to H$ is a $(1, K)$-quasi-isometry
between groups with left-invariant pseudometrics and $g \in G$ is an almost dead end of depth $D$
and margin $M$, then $f(1)^{-1} f(g)$ is an almost dead end of depth $D - 2K$ and margin
$M + 3K$. -/
theorem IsAlmostDeadEnd.of_isQuasiIsometry
    (hG : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    (hH : ∀ a b c : H, dist (a * b) (a * c) = dist b c)
    {K D M : ℝ} {f : G → H} (hf : Metric.IsQuasiIsometry 1 K f) {g : G}
    (hg : IsAlmostDeadEnd (fun x : G ↦ dist (1 : G) x) D M g) :
    IsAlmostDeadEnd (fun y : H ↦ dist (1 : H) y) (D - 2 * K) (M + 3 * K) ((f 1)⁻¹ * f g) := by
  let f' : G → H := fun x ↦ (f 1)⁻¹ * f x
  have hf' : Metric.IsQuasiIsometry 1 K f' := by
    refine ⟨⟨le_rfl, hf.isQuasiIsometricEmbedding.nonneg, fun x x' ↦ ?_⟩, fun y ↦ ?_⟩
    · simp only [f', hH]; exact hf.isQuasiIsometricEmbedding.2.2 x x'
    · obtain ⟨x, hx⟩ := hf.exists_dist_le (f 1 * y)
      refine ⟨x, ?_⟩
      have hdist : dist ((f 1)⁻¹ * f x) y = dist (f x) (f 1 * y) := by
        rw [← hH (f 1) ((f 1)⁻¹ * f x) y, mul_inv_cancel_left]
      exact hdist.trans_le hx
  exact hg.of_isQuasiIsometry_of_map_one hG hH hf' (inv_mul_cancel (f 1))

/-- Rough-isometry preservation of almost deep pockets: if $f : G \to H$ is a
$(1, K)$-quasi-isometry between groups with left-invariant pseudometrics and
$(G, \mathrm{dist}(1, \cdot))$ has almost deep pockets of margin $M$, then
$(H, \mathrm{dist}(1, \cdot))$ has almost deep pockets of margin $M + 3K$. -/
theorem HasAlmostDeepPockets.of_isQuasiIsometry
    (hG : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    (hH : ∀ a b c : H, dist (a * b) (a * c) = dist b c)
    {K M : ℝ} {f : G → H} (hf : Metric.IsQuasiIsometry 1 K f)
    (h : HasAlmostDeepPockets (fun x : G ↦ dist (1 : G) x) M) :
    HasAlmostDeepPockets (fun y : H ↦ dist (1 : H) y) (M + 3 * K) := fun D ↦
  let ⟨g, hg⟩ := h (D + 2 * K)
  ⟨(f 1)⁻¹ * f g, by simpa only [add_sub_cancel_right] using hg.of_isQuasiIsometry hG hH hf⟩

end RoughIsometry

section RoughIsometryWordDist

private lemma isQuasiIsometry_toGroup {G H : Type*} [PseudoMetricSpace G] [Group H]
    {S : Set H} [Fact (Subgroup.closure S = ⊤)] {K : ℝ} {f : G → WithWordDist S}
    (hf : Metric.IsQuasiIsometry 1 K f) :
    @Metric.IsQuasiIsometry G H _
      (PseudoMetricSpace.induced (WithWordDist.ofGroup (A := S)) inferInstance)
      1 K (fun x ↦ (f x).toGroup) := by
  refine ⟨⟨le_rfl, hf.isQuasiIsometricEmbedding.nonneg, fun x x' ↦ ?_⟩, fun y ↦ ?_⟩
  · exact hf.isQuasiIsometricEmbedding.2.2 x x'
  · exact hf.exists_dist_le (.ofGroup y)

/-- Transfer of almost dead ends from a group $(G, \mathrm{dist})$ with left-invariant pseudometric
to `(H, wordLength S)` along a $(1, K)$-quasi-isometry $f : G \to \mathrm{WithWordDist}\ S$
satisfying $f(1) = \mathrm{ofGroup}(1)$. -/
theorem IsAlmostDeadEnd.to_wordLength_of_isQuasiIsometry_of_map_one
    {G H : Type*} [Group G] [PseudoMetricSpace G] [Group H]
    (hG : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    {S : Set H} [Fact (Subgroup.closure S = ⊤)] {K D M : ℝ} {f : G → WithWordDist S}
    (hf : Metric.IsQuasiIsometry 1 K f) (hf1 : f 1 = .ofGroup 1) {g : G}
    (hg : IsAlmostDeadEnd (fun x : G ↦ dist (1 : G) x) D M g) :
    IsAlmostDeadEnd (fun y : H ↦ (wordLength S y : ℝ)) (D - 2 * K) (M + 3 * K)
      (f g).toGroup := by
  let pmH : PseudoMetricSpace H :=
    PseudoMetricSpace.induced (WithWordDist.ofGroup (A := S)) inferInstance
  have hres := @IsAlmostDeadEnd.of_isQuasiIsometry_of_map_one G H _ _ _ pmH hG
    (wordDist_mul_left S) K D M (fun x ↦ (f x).toGroup) (isQuasiIsometry_toGroup hf)
    (by simp [hf1]) g hg
  simpa only [dist, pmH, PseudoMetricSpace.induced, dist_withWordDist,
    WithWordDist.toGroup_ofGroup, wordDist_def, inv_one, one_mul] using hres

/-- Transfer of `Group.HasAlmostDeepPockets` from a group $(G, \mathrm{dist})$ with
left-invariant pseudometric to `(H, wordLength S)` along a $(1, K)$-quasi-isometry
$f : G \to \mathrm{WithWordDist}\ S$. -/
theorem HasAlmostDeepPockets.to_wordLength_of_isQuasiIsometry
    {G H : Type*} [Group G] [PseudoMetricSpace G] [Group H]
    (hG : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    {S : Set H} [Fact (Subgroup.closure S = ⊤)] {K M : ℝ} {f : G → WithWordDist S}
    (hf : Metric.IsQuasiIsometry 1 K f)
    (h : HasAlmostDeepPockets (fun x : G ↦ dist (1 : G) x) M) :
    HasAlmostDeepPockets (fun y : H ↦ (wordLength S y : ℝ)) (M + 3 * K) := by
  let pmH : PseudoMetricSpace H :=
    PseudoMetricSpace.induced (WithWordDist.ofGroup (A := S)) inferInstance
  have hres := @HasAlmostDeepPockets.of_isQuasiIsometry G H _ _ _ pmH hG
    (wordDist_mul_left S) K M (fun x ↦ (f x).toGroup) (isQuasiIsometry_toGroup hf) h
  simpa only [dist, pmH, PseudoMetricSpace.induced, dist_withWordDist,
    WithWordDist.toGroup_ofGroup, wordDist_def, inv_one, one_mul] using hres

end RoughIsometryWordDist

end Group

namespace Metric

section Warshall

/-- Warshall's promotion lemma: if $f : X \to \mathbb{N}$ satisfies $f(x') < f(x) + M$ on the
closed ball $\overline{B}(x, D)$, then some point $x' \in \overline{B}(x, D)$ attains a local
maximum of $f$ on $\overline{B}(x', \lfloor D / M \rfloor)$. -/
theorem exists_max_closedBall_of_lt_add {X : Type*} [PseudoMetricSpace X]
    (f : X → ℕ) (D M : ℕ) (x : X)
    (hx : ∀ x' ∈ closedBall x (D : ℝ), f x' < f x + M) :
    ∃ x' ∈ closedBall x (D : ℝ),
      ∀ y ∈ closedBall x' ((D / M : ℕ) : ℝ), f y ≤ f x' := by
  by_contra! hno
  let r : ℕ := D / M
  have hstep : ∀ k : ℕ, k ≤ M →
      ∃ x' : X, dist x' x ≤ ((k * r : ℕ) : ℝ) ∧ f x + k ≤ f x' := by
    intro k hk; induction k with
    | zero => exact ⟨x, by simp, le_rfl⟩
    | succ k ih =>
      obtain ⟨x_k, hdist_k, hf_k⟩ := ih (Nat.le_of_succ_le hk)
      have hkr_le : k * r ≤ D :=
        (Nat.mul_le_mul_right r (Nat.le_of_succ_le hk)).trans (Nat.mul_div_le D M)
      obtain ⟨y, hy_mem, hy_gt⟩ := hno x_k (hdist_k.trans (Nat.cast_le.mpr hkr_le))
      refine ⟨y, ?_, by omega⟩
      calc dist y x ≤ dist y x_k + dist x_k x := dist_triangle y x_k x
        _ ≤ (r : ℝ) + ((k * r : ℕ) : ℝ) := add_le_add hy_mem hdist_k
        _ = (((k + 1) * r : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨x_M, hdist_M, hf_M⟩ := hstep M le_rfl
  have hlt := hx x_M (hdist_M.trans (Nat.cast_le.mpr (Nat.mul_div_le D M)))
  omega

end Warshall

end Metric

namespace Group

section WarshallGroup

/-- Word-metric corollary of Warshall's promotion lemma: if $\langle S \rangle = G$ and $g \in G$
is an almost dead end of depth $D$ and margin $M - 1$ ($1 \le M$), then there exists a genuine
dead end $g'$ of depth $\lfloor D / M \rfloor$ within word distance $D$ of $g$. -/
theorem exists_isDeadEnd_of_isAlmostDeadEnd {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {D M : ℕ} (hM : 1 ≤ M) {g : G}
    (hg : IsAlmostDeadEnd (fun x ↦ (wordLength S x : ℝ)) (D : ℝ) ((M - 1 : ℕ) : ℝ) g) :
    ∃ g' : G, wordDist S g g' ≤ (D : ℝ) ∧
      IsDeadEnd (fun x ↦ (wordLength S x : ℝ)) ((D / M : ℕ) : ℝ) g' := by
  let _ : MetricSpace (WithWordDist S) := metricSpaceWithWordDist hS
  have hx : ∀ x' ∈ Metric.closedBall (WithWordDist.ofGroup (A := S) g) (D : ℝ),
      wordLength S x'.toGroup < wordLength S g + M := by
    intro x' hx'
    have hx'd : wordDist S g x'.toGroup ≤ (D : ℝ) := by
      rw [Metric.mem_closedBall, dist_comm] at hx'; exact hx'
    have halm := hg (g⁻¹ * x'.toGroup) (by rwa [wordDist_def] at hx'd)
    dsimp only at halm; rw [mul_inv_cancel_left] at halm
    have halm_nat : wordLength S x'.toGroup ≤ wordLength S g + (M - 1) := by exact_mod_cast halm
    omega
  obtain ⟨x', hx'_mem, hx'_max⟩ := Metric.exists_max_closedBall_of_lt_add
    (fun x : WithWordDist S ↦ wordLength S x.toGroup) D M (WithWordDist.ofGroup g) hx
  refine ⟨x'.toGroup, by rw [Metric.mem_closedBall, dist_comm] at hx'_mem; exact hx'_mem,
    fun h hh ↦ ?_⟩
  have hy_mem : WithWordDist.ofGroup (A := S) (x'.toGroup * h) ∈
      Metric.closedBall x' ((D / M : ℕ) : ℝ) := by
    change dist (WithWordDist.ofGroup (A := S) (x'.toGroup * h)) x' ≤ ((D / M : ℕ) : ℝ)
    rw [dist_comm]
    change wordDist S x'.toGroup (x'.toGroup * h) ≤ ((D / M : ℕ) : ℝ)
    rwa [wordDist_def, inv_mul_cancel_left]
  dsimp only; exact_mod_cast hx'_max (WithWordDist.ofGroup (x'.toGroup * h)) hy_mem

end WarshallGroup

section DirectProducts

section GenSets

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The standard-like generating set $\bigcup_i \iota_i(S_i)$ of a direct product $\prod_i G_i$,
where $\iota_i$ is `Pi.mulSingle i`. -/
def prodStdGenSet [DecidableEq ι] (S : ∀ i, Set (G i)) : Set (∀ i, G i) :=
  ⋃ i, Pi.mulSingle i '' S i

lemma prodStdGenSet_def [DecidableEq ι] (S : ∀ i, Set (G i)) :
    prodStdGenSet S = ⋃ i, Pi.mulSingle i '' S i := rfl

@[simp, grind =] lemma mem_prodStdGenSet_iff [DecidableEq ι] {S : ∀ i, Set (G i)}
    {f : ∀ i, G i} : f ∈ prodStdGenSet S ↔ ∃ i, ∃ s ∈ S i, Pi.mulSingle i s = f := by
  simp [prodStdGenSet_def]

/-- The cubical-like generating set $\{ f \in \prod_i G_i : \forall i, f_i \in S_i \cup \{1\} \}$
of a direct product $\prod_i G_i$. -/
def prodCubeGenSet (S : ∀ i, Set (G i)) : Set (∀ i, G i) := {f | ∀ i, f i ∈ S i ∪ {1}}

lemma prodCubeGenSet_def (S : ∀ i, Set (G i)) :
    prodCubeGenSet S = {f | ∀ i, f i ∈ S i ∪ {1}} := rfl

@[simp, grind =] lemma mem_prodCubeGenSet_iff {S : ∀ i, Set (G i)} {f : ∀ i, G i} :
    f ∈ prodCubeGenSet S ↔ ∀ i, f i ∈ S i ∪ {1} := Iff.rfl

private lemma list_prod_mulSingle_apply [DecidableEq ι] (f : ∀ i, G i) :
    ∀ {l : List ι}, l.Nodup → ∀ j : ι,
      (l.map fun i ↦ Pi.mulSingle i (f i)).prod j = if j ∈ l then f j else 1
  | [], _, _ => by simp
  | a :: l, hnd, j => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_apply f hnd.2 j]
    by_cases hja : j = a
    · subst hja; simp [hnd.1]
    · simp [hja]

private lemma list_prod_mulSingle_eq [Fintype ι] [DecidableEq ι] (f : ∀ i, G i) :
    (Finset.univ.toList.map fun i ↦ Pi.mulSingle i (f i)).prod = f := by
  ext j; rw [list_prod_mulSingle_apply f (Finset.nodup_toList _) j]; simp

private lemma list_prod_eval (w : List (∀ i, G i)) (i : ι) :
    (w.map fun f ↦ f i).prod = w.prod i := by
  induction w with | nil => simp | cons f w ih => simp [ih]

private lemma list_prod_map_mulSingle [DecidableEq ι] (i : ι) (w : List (G i)) :
    (w.map (Pi.mulSingle (M := G) i)).prod = Pi.mulSingle i w.prod := by
  induction w with | nil => simp | cons a w ih => simp [ih, Pi.mulSingle_mul]

private lemma mulSingle_mem_symmUnit_prodStdGenSet [DecidableEq ι] {S : ∀ i, Set (G i)}
    {i : ι} {a : G i} (ha : a ∈ symmUnit (S i)) :
    Pi.mulSingle i a ∈ symmUnit (prodStdGenSet S) := by
  rcases mem_symmUnit_iff.mp ha with hS | hinv | rfl
  · exact subset_symmUnit _ (mem_prodStdGenSet_iff.mpr ⟨i, a, hS, rfl⟩)
  · exact mem_symmUnit_iff.mpr
      (Or.inr (Or.inl (mem_prodStdGenSet_iff.mpr ⟨i, a⁻¹, hinv, Pi.mulSingle_inv i a⟩)))
  · simp

private lemma exists_mulSingle_of_mem_symmUnit_prodStdGenSet [DecidableEq ι] {S : ∀ i, Set (G i)}
    {f : ∀ i, G i} (hf : f ∈ symmUnit (prodStdGenSet S)) :
    f = 1 ∨ ∃ i : ι, ∃ a ∈ symmUnit (S i), f = Pi.mulSingle i a := by
  rcases mem_symmUnit_iff.mp hf with hS | hinv | rfl
  · obtain ⟨i, s, hs, rfl⟩ := mem_prodStdGenSet_iff.mp hS
    exact Or.inr ⟨i, s, subset_symmUnit _ hs, rfl⟩
  · obtain ⟨i, s, hs, hpi⟩ := mem_prodStdGenSet_iff.mp hinv
    refine Or.inr ⟨i, s⁻¹, mem_symmUnit_iff.mpr (Or.inr (Or.inl (by simpa using hs))), ?_⟩
    rw [← inv_inv f, ← hpi, Pi.mulSingle_inv]
  · exact Or.inl rfl

private lemma sum_length_filter_ne_one_le [Fintype ι] [DecidableEq ι]
    [∀ i, DecidableEq (G i)] {S : ∀ i, Set (G i)} :
    ∀ w : List (∀ i, G i), (∀ f ∈ w, f ∈ symmUnit (prodStdGenSet S)) →
      ∑ i : ι, (w.filter fun f ↦ decide (f i ≠ 1)).length ≤ w.length
  | [], _ => by simp
  | f :: w, hw => by
    have hih := sum_length_filter_ne_one_le w fun x hx ↦ hw x (List.mem_cons_of_mem f hx)
    have hle1 : ∑ i : ι, (if f i ≠ 1 then 1 else 0) ≤ 1 := by
      rcases exists_mulSingle_of_mem_symmUnit_prodStdGenSet (hw f List.mem_cons_self) with
        rfl | ⟨j, a, _, rfl⟩
      · simp
      · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
          (by simp : (∑ i : ι, if i = j then 1 else 0) ≤ 1)
        by_cases hij : i = j
        · simp only [hij]; split_ifs <;> omega
        · simp [hij]
    have hstep : ∀ i : ι, ((f :: w).filter fun x ↦ decide (x i ≠ 1)).length =
        (w.filter fun x ↦ decide (x i ≠ 1)).length + if f i ≠ 1 then 1 else 0 := fun i ↦ by
      rw [List.filter_cons]; by_cases hfi : f i ≠ 1 <;> simp [hfi, Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, List.length_cons]; omega

/-- When each $S_i$ generates $G_i$, `Group.prodStdGenSet S` generates $\prod_i G_i$. -/
theorem closure_prodStdGenSet [Finite ι] [DecidableEq ι] {S : ∀ i, Set (G i)}
    (hGen : ∀ i, Subgroup.closure (S i) = ⊤) : Subgroup.closure (prodStdGenSet S) = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmem : ∀ i : ι, ∀ x ∈ Subgroup.closure (S i),
      Pi.mulSingle i x ∈ Subgroup.closure (prodStdGenSet S) := fun i x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem s hs => exact Subgroup.subset_closure (mem_prodStdGenSet_iff.mpr ⟨i, s, hs, rfl⟩)
    | one => rw [Pi.mulSingle_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [Pi.mulSingle_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [Pi.mulSingle_inv]; exact Subgroup.inv_mem _ ih
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rw [← list_prod_mulSingle_eq g]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact hmem i (g i) (hGen i ▸ Subgroup.mem_top _)

/-- If each $S_i$ is a symmetric generating set of $G_i$, then `Group.prodStdGenSet S` is a
symmetric generating set of $\prod_i G_i$. -/
theorem isSymmetricGeneratingSet_prodStdGenSet [Finite ι] [DecidableEq ι] {S : ∀ i, Set (G i)}
    (hS : ∀ i, IsSymmetricGeneratingSet (S i)) :
    IsSymmetricGeneratingSet (prodStdGenSet S) := by
  refine ⟨?_, closure_prodStdGenSet fun i ↦ (hS i).closure_eq_top⟩
  ext f; simp only [Set.mem_inv, mem_prodStdGenSet_iff]
  exact ⟨fun ⟨i, s, hs, hpi⟩ ↦ ⟨i, s⁻¹, (hS i).inv_mem hs,
      by rw [← inv_inv f, ← hpi, Pi.mulSingle_inv]⟩,
    fun ⟨i, s, hs, hpi⟩ ↦
      ⟨i, s⁻¹, (hS i).inv_mem hs, by rw [← hpi, Pi.mulSingle_inv]⟩⟩

/-- Exact word-length formula for `Group.prodStdGenSet`: when each $S_i$ generates $G_i$,
$|g|_{S_{\mathrm{std}}} = \sum_i |g_i|_{S_i}$. -/
theorem wordLength_prodStdGenSet [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (G i)}
    (hGen : ∀ i, Subgroup.closure (S i) = ⊤) (g : ∀ i, G i) :
    wordLength (prodStdGenSet S) g = ∑ i : ι, wordLength (S i) (g i) := by
  classical
  apply le_antisymm
  · have hsingle : ∀ i : ι,
        wordLength (prodStdGenSet S) (Pi.mulSingle i (g i)) ≤
          wordLength (S i) (g i) := fun i ↦ by
      have hgi : g i ∈ Submonoid.closure (symmUnit (S i)) := by
        rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hGen i]; trivial
      obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hgi
      have hw' : Monoid.IsWordOver (symmUnit (prodStdGenSet S))
          (w.map (Pi.mulSingle i)) (Pi.mulSingle i (g i)) := by
        refine ⟨fun x hx ↦ ?_, by rw [list_prod_map_mulSingle, hw.2]⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact mulSingle_mem_symmUnit_prodStdGenSet (hw.1 a ha)
      rw [wordLength_def]
      exact (Monoid.setWordLength_le_length hw').trans_eq (by simp [hlen, wordLength_def])
    have hlist : ∀ l : List ι,
        wordLength (prodStdGenSet S) (l.map fun i ↦ Pi.mulSingle i (g i)).prod ≤
          (l.map fun i ↦ wordLength (S i) (g i)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        exact (wordLength_mul_le (closure_prodStdGenSet hGen) _ _).trans
          (Nat.add_le_add (hsingle i) ih)
    simpa [list_prod_mulSingle_eq, Finset.sum_toList] using hlist Finset.univ.toList
  · have hg : g ∈ Submonoid.closure (symmUnit (prodStdGenSet S)) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        closure_prodStdGenSet hGen]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
    have hcoord : ∀ i : ι,
        wordLength (S i) (g i) ≤ (w.filter fun f ↦ decide (f i ≠ 1)).length := fun i ↦ by
      have hwi : Monoid.IsWordOver (symmUnit (S i))
          ((w.map fun f ↦ f i).filter (· != 1)) (g i) := by
        refine ⟨fun a ha ↦ ?_, by rw [List.prod_filter_bne_one, list_prod_eval, hw.2]⟩
        obtain ⟨ha_map, _⟩ := List.mem_filter.mp ha
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha_map
        rcases exists_mulSingle_of_mem_symmUnit_prodStdGenSet (hw.1 f hf) with
          rfl | ⟨j, a, ha', rfl⟩
        · simp
        · by_cases hij : i = j
          · subst hij; simpa using ha'
          · simp [hij]
      have hfn : ((· != 1) ∘ fun f : ∀ j, G j ↦ f i) = fun f ↦ decide (f i ≠ 1) := by
        funext f; by_cases hfi : f i = 1 <;> simp [hfi]
      exact (Monoid.setWordLength_le_length hwi).trans_eq
        (by rw [List.filter_map, List.length_map, hfn])
    calc ∑ i : ι, wordLength (S i) (g i)
        ≤ ∑ i : ι, (w.filter fun f ↦ decide (f i ≠ 1)).length :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ ≤ w.length := sum_length_filter_ne_one_le w hw.1
      _ = wordLength (prodStdGenSet S) g := hlen

/-- When each $S_i$ generates $G_i$, `Group.prodCubeGenSet S` generates $\prod_i G_i$. -/
theorem closure_prodCubeGenSet [Finite ι] {S : ∀ i, Set (G i)}
    (hGen : ∀ i, Subgroup.closure (S i) = ⊤) : Subgroup.closure (prodCubeGenSet S) = ⊤ := by
  classical
  have hsub : prodStdGenSet S ⊆ prodCubeGenSet S := fun f hf ↦ by
    obtain ⟨i, s, hs, rfl⟩ := mem_prodStdGenSet_iff.mp hf
    intro j; by_cases hij : j = i
    · subst hij; exact Or.inl (by simpa using hs)
    · simp [hij]
  exact eq_top_iff.mpr ((closure_prodStdGenSet hGen).symm ▸ Subgroup.closure_mono hsub)

/-- If each $S_i$ is a symmetric generating set of $G_i$, then `Group.prodCubeGenSet S` is a
symmetric generating set of $\prod_i G_i$. -/
theorem isSymmetricGeneratingSet_prodCubeGenSet [Finite ι] {S : ∀ i, Set (G i)}
    (hS : ∀ i, IsSymmetricGeneratingSet (S i)) :
    IsSymmetricGeneratingSet (prodCubeGenSet S) := by
  refine ⟨?_, closure_prodCubeGenSet fun i ↦ (hS i).closure_eq_top⟩
  ext f; simp only [Set.mem_inv, mem_prodCubeGenSet_iff, Pi.inv_apply, Set.mem_union,
    Set.mem_singleton_iff, inv_eq_one]
  refine ⟨fun hf i ↦ ?_, fun hf i ↦ ?_⟩ <;> rcases hf i with hSi | hi
  exacts [Or.inl (by simpa using (hS i).inv_mem hSi), Or.inr hi,
    Or.inl ((hS i).inv_mem hSi), Or.inr hi]

/-- Exact word-length formula for `Group.prodCubeGenSet`: when each $S_i$ is a symmetric
generating set of $G_i$, $|g|_{S_{\mathrm{cube}}} = \sup_i |g_i|_{S_i}$. -/
theorem wordLength_prodCubeGenSet [Fintype ι] {S : ∀ i, Set (G i)}
    (hS : ∀ i, IsSymmetricGeneratingSet (S i)) (g : ∀ i, G i) :
    wordLength (prodCubeGenSet S) g = Finset.univ.sup fun i ↦ wordLength (S i) (g i) := by
  classical
  let N : ℕ := Finset.univ.sup fun i ↦ wordLength (S i) (g i)
  apply le_antisymm
  · have hmem : ∀ i : ι, ∃ w : List (G i),
        Monoid.IsWordOver (S i ∪ {1}) w (g i) ∧ w.length = N := fun i ↦ by
      have hpow : g i ∈ symmUnit (S i) ^ N :=
        mem_symmUnit_pow_of_wordLength_le ((hS i).closure_eq_top ▸ Subgroup.mem_top (g i))
          (Finset.le_sup (f := fun j ↦ wordLength (S j) (g j)) (Finset.mem_univ i))
      rw [show symmUnit (S i) = S i ∪ {1} by rw [symmUnit_def, (hS i).inv_eq, Set.union_self]]
        at hpow
      exact Monoid.mem_pow_iff_exists_isWordOver.mp hpow
    choose w hw hlen using hmem
    let f : Fin N → ∀ i, G i := fun k i ↦ (w i)[k.val]'(by rw [hlen i]; exact k.isLt)
    have hf_word : Monoid.IsWordOver (symmUnit (prodCubeGenSet S)) (List.ofFn f) g := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        exact subset_symmUnit _ fun i ↦ (hw i).1 _ (List.getElem_mem _)
      · ext i; rw [← list_prod_eval (List.ofFn f) i, List.map_ofFn]
        have hlist : (List.ofFn fun k : Fin N ↦ f k i) = w i :=
          List.ext_getElem (by simp [hlen i]) fun m hm₁ hm₂ ↦ by simp [f]
        dsimp only [Function.comp_def]; rw [hlist, (hw i).2]
    exact (Monoid.setWordLength_le_length hf_word).trans_eq List.length_ofFn
  · refine Finset.sup_le fun i _ ↦ ?_
    have hg : g ∈ Submonoid.closure (symmUnit (prodCubeGenSet S)) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        closure_prodCubeGenSet fun j ↦ (hS j).closure_eq_top]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
    have hw_i : Monoid.IsWordOver (symmUnit (S i)) (w.map fun f ↦ f i) (g i) := by
      refine ⟨fun a ha ↦ ?_, by rw [list_prod_eval w i, hw.2]⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      have hf' := hw.1 f hf
      rw [symmUnit_def, (isSymmetricGeneratingSet_prodCubeGenSet hS).inv_eq, Set.union_self] at hf'
      rw [symmUnit_def, (hS i).inv_eq, Set.union_self]
      rcases hf' with hC | rfl
      · exact hC i
      · exact Or.inr rfl
    rw [wordLength_def]
    exact (Monoid.setWordLength_le_length hw_i).trans_eq (by simp [hlen, wordLength_def])

end GenSets

section InfiniteWordLengthAndProducts

/-- In an infinite group with a finite generating set $S$, every word sphere of radius
$n \in \mathbb{N}$ is nonempty. -/
theorem exists_wordLength_eq {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (hFin : S.Finite) (n : ℕ) :
    ∃ w : G, wordLength S w = n := by
  obtain ⟨z, hz⟩ := (finite_setOf_wordLength_le hGen hFin n).infinite_compl.nonempty
  have hzn : n ≤ wordLength S z := le_of_not_ge fun hle ↦ hz hle
  have hz_cl : z ∈ Submonoid.closure (symmUnit S) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hGen]; trivial
  obtain ⟨u, hu, hulen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hz_cl
  have hulen' : u.length = wordLength S z := hulen
  refine ⟨(u.take n).prod, le_antisymm ?_ ?_⟩
  · have htake_word : Monoid.IsWordOver (symmUnit S) (u.take n) (u.take n).prod :=
      ⟨fun a ha ↦ hu.1 a (List.mem_of_mem_take ha), rfl⟩
    exact (Monoid.setWordLength_le_length htake_word).trans_eq
      (by rw [List.length_take, hulen']; omega)
  · have hdrop_word : Monoid.IsWordOver (symmUnit S) (u.drop n) (u.drop n).prod :=
      ⟨fun a ha ↦ hu.1 a (List.mem_of_mem_drop ha), rfl⟩
    have hdrop_le : wordLength S (u.drop n).prod ≤ wordLength S z - n :=
      (Monoid.setWordLength_le_length hdrop_word).trans_eq (by rw [List.length_drop, hulen'])
    have hprod : z = (u.take n).prod * (u.drop n).prod := by
      rw [← List.prod_append, List.take_append_drop, hu.2]
    have hmul := wordLength_mul_le hGen (u.take n).prod (u.drop n).prod
    rw [← hprod] at hmul; omega

/-- In an infinite group with a finite generating set $S$, every dead end of depth $2D$ ($D \in
\mathbb{N}$) has word length at least $D$. -/
theorem le_wordLength_of_isDeadEnd {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (hFin : S.Finite) {D : ℕ} {g : G}
    (hg : IsDeadEnd (fun x ↦ (wordLength S x : ℝ)) ((2 * D : ℕ) : ℝ) g) :
    D ≤ wordLength S g := by
  by_contra! hlt
  obtain ⟨w, hw⟩ := exists_wordLength_eq hGen hFin D
  have hstep_len : wordLength S (g⁻¹ * w) ≤ 2 * D :=
    (wordLength_mul_le hGen g⁻¹ w).trans (by rw [wordLength_inv, hw]; omega)
  have hdead := hg (g⁻¹ * w) (Nat.cast_le.mpr hstep_len)
  dsimp only at hdead; rw [mul_inv_cancel_left, hw] at hdead
  have hdead_nat : D ≤ wordLength S g := by exact_mod_cast hdead
  omega

/-- Cubical direct-product deep pockets: if some factor $(G_j, S_j)$ is infinite, finitely
generated by $S_j$, and has deep pockets, and every $(G_i, S_i)$ is a symmetric generating pair,
then $\prod_i G_i$ with `Group.prodCubeGenSet S` has deep pockets. -/
theorem hasDeepPockets_prodCubeGenSet {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] {S : ∀ i, Set (G i)} (hS : ∀ i, IsSymmetricGeneratingSet (S i))
    (j : ι) (hFin : (S j).Finite) (hInf : Infinite (G j))
    (hj : HasDeepPockets (fun x ↦ (wordLength (S j) x : ℝ))) :
    HasDeepPockets (fun x : ∀ i, G i ↦ (wordLength (prodCubeGenSet S) x : ℝ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro D_real
  let D : ℕ := Nat.ceil (max D_real 0)
  have hD_le : D_real ≤ (D : ℝ) := (le_max_left D_real 0).trans (Nat.le_ceil _)
  obtain ⟨g_j, hg_j⟩ := hj ((2 * D : ℕ) : ℝ)
  have hlen_gj : D ≤ wordLength (S j) g_j :=
    le_wordLength_of_isDeadEnd (hS j).closure_eq_top hFin hg_j
  have hg_j_D := hg_j.mono (Nat.cast_le.mpr (by omega : D ≤ 2 * D))
  refine ⟨Pi.mulSingle j g_j, fun h hh ↦ ?_⟩
  dsimp only at hh ⊢
  have hh_le : wordLength (prodCubeGenSet S) h ≤ D := by exact_mod_cast hh.trans hD_le
  rw [wordLength_prodCubeGenSet hS] at hh_le ⊢
  have hg_len : (Finset.univ.sup fun i ↦ wordLength (S i) (Pi.mulSingle j g_j i)) =
      wordLength (S j) g_j := le_antisymm
    (Finset.sup_le fun i _ ↦ by rcases eq_or_ne i j with rfl | hij <;> simp [*])
    ((by simp : wordLength (S j) g_j ≤ wordLength (S j) (Pi.mulSingle j g_j j)).trans
      (Finset.le_sup (f := fun i ↦ wordLength (S i) (Pi.mulSingle j g_j i)) (Finset.mem_univ j)))
  rw [wordLength_prodCubeGenSet hS, hg_len]
  refine Nat.cast_le.mpr (Finset.sup_le fun i _ ↦ ?_)
  have hhi_nat : wordLength (S i) (h i) ≤ D :=
    (Finset.le_sup (f := fun k ↦ wordLength (S k) (h k)) (Finset.mem_univ i)).trans hh_le
  by_cases hij : i = j
  · subst hij
    simpa [Pi.mulSingle_apply] using Nat.cast_le.mp (hg_j_D (h i) (Nat.cast_le.mpr hhi_nat))
  · simpa [hij] using hhi_nat.trans hlen_gj

/-- Standard direct-product obstruction to deep pockets: if some factor $(G_j, S_j)$ does not have
deep pockets and every $S_i$ generates $G_i$, then $\prod_i G_i$ with `Group.prodStdGenSet S` does
not have deep pockets. -/
theorem not_hasDeepPockets_prodStdGenSet {ι : Type*} [Finite ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    (hGen : ∀ i, Subgroup.closure (S i) = ⊤) (j : ι)
    (hj : ¬ HasDeepPockets (fun x ↦ (wordLength (S j) x : ℝ))) :
    ¬ HasDeepPockets (fun x : ∀ i, G i ↦ (wordLength (prodStdGenSet S) x : ℝ)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro hdeep
  rw [hasDeepPockets_iff] at hj; push Not at hj
  obtain ⟨D, hD⟩ := hj; obtain ⟨g, hg⟩ := hdeep D
  have hgj := hD (g j); rw [isDeadEnd_iff] at hgj; push Not at hgj
  obtain ⟨h_j, hh_j_le, hh_j_gt⟩ := hgj
  have h_len : (wordLength (prodStdGenSet S) (Pi.mulSingle j h_j) : ℝ) ≤ D := by
    rw [wordLength_prodStdGenSet hGen, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    simpa using hh_j_le
  have hdead := hg (Pi.mulSingle j h_j) h_len
  dsimp only at hdead; rw [wordLength_prodStdGenSet hGen, wordLength_prodStdGenSet hGen] at hdead
  have hlt_nat : wordLength (S j) (g j) < wordLength (S j) ((g * Pi.mulSingle j h_j) j) := by
    exact_mod_cast (by simpa [Pi.mulSingle_apply] using hh_j_gt :
      (wordLength (S j) (g j) : ℝ) < (wordLength (S j) ((g * Pi.mulSingle j h_j) j) : ℝ))
  have hsum_lt : (∑ i : ι, wordLength (S i) (g i)) <
      ∑ i : ι, wordLength (S i) ((g * Pi.mulSingle j h_j) i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, hlt_nat⟩
    by_cases hij : i = j
    · subst hij; exact hlt_nat.le
    · simp [hij]
  have hdead_nat : ∑ i : ι, wordLength (S i) ((g * Pi.mulSingle j h_j) i) ≤
      ∑ i : ι, wordLength (S i) (g i) := by exact_mod_cast hdead
  omega

end InfiniteWordLengthAndProducts

end DirectProducts

end Group

end
