module

public import PaperLib.Optimization.MonotoneOperator.Basic
public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Banach-Space Monotone Operators, Fitzpatrick Functions, and Quadratic Minorants

Monotone and maximally monotone set-valued operators `T : X → Set (StrongDual ℝ X)` on real
topological vector, seminormed, and normed spaces; the Fitzpatrick function `fitzpatrickDual` on
`X × X*` together with its extended-real infimum representation, epigraphical and effective-domain
convexity, norm-by-weak-star and norm-by-norm lower semicontinuity, and Fitzpatrick's variational
graph characterization; the Fréchet–Riesz pushforward `toDualOp` bridging self-dual Hilbert-space
operators `A : H → Set H` with dual operators; the Bauschke–Combettes quadratic minorant theorem via
Moreau's unit-step envelope decomposition; and infinite-dimensional non-vacuity and sharpness
witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- **Dual monotone & maximal monotone operators**: `MonotoneOperator.IsDualMonotone`,
  `MonotoneOperator.IsMaximalDualMonotone`, `MonotoneOperator.isMaximalDualMonotone_iff_forall_mem`,
  `MonotoneOperator.IsMaximalDualMonotone.mem_of_monotone`,
  `MonotoneOperator.IsMaximalDualMonotone.eq_of_subset`,
  `MonotoneOperator.IsMaximalDualMonotone.graph_nonempty`,
  `MonotoneOperator.IsDualMonotone.exists_isMaximalDualMonotone_extension`,
  `MonotoneOperator.isDualMonotone_ofFun_iff_isMonotone`,
  `MonotoneOperator.isMaximalDualMonotone_ofFun_iff`,
  `MonotoneOperator.IsMaximalDualMonotone.eq_of_forall_nonneg_ofFun`.
- **Banach-space Fitzpatrick function**: `MonotoneOperator.fitzpatrickDual`,
  `MonotoneOperator.fitzpatrickDual_le_iff`, `MonotoneOperator.le_fitzpatrickDual`,
  `MonotoneOperator.fitzpatrickDual_mono`, `MonotoneOperator.fitzpatrickDual_eq_bot_iff`,
  `MonotoneOperator.fitzpatrickDual_ne_bot`, `MonotoneOperator.fitzpatrickDual_empty`,
  `MonotoneOperator.fitzpatrickDual_eq_sub_iInf`, `MonotoneOperator.fitzpatrick_eq_sub_iInf`,
  `MonotoneOperator.convex_epigraph_fitzpatrickDual`,
  `MonotoneOperator.convex_effectiveDomain_fitzpatrickDual`,
  `MonotoneOperator.lowerSemicontinuous_fitzpatrickDual_weakDual`,
  `MonotoneOperator.lowerSemicontinuous_fitzpatrickDual`,
  `MonotoneOperator.fitzpatrickDual_le_apply_iff`,
  `MonotoneOperator.IsDualMonotone.fitzpatrickDual_eq_apply_of_mem`,
  `MonotoneOperator.IsMaximalDualMonotone.apply_le_fitzpatrickDual`,
  `MonotoneOperator.IsMaximalDualMonotone.fitzpatrickDual_le_apply_iff`,
  `MonotoneOperator.IsMaximalDualMonotone.fitzpatrickDual_eq_apply_iff`,
  `MonotoneOperator.IsMaximalDualMonotone.lt_fitzpatrickDual_of_notMem`.
- **Fréchet–Riesz Hilbert bridge**: `MonotoneOperator.toDualOp`,
  `MonotoneOperator.mem_toDualOp_iff`, `MonotoneOperator.effectiveDomain_toDualOp`,
  `MonotoneOperator.graph_toDualOp`, `MonotoneOperator.isDualMonotone_toDualOp_iff`,
  `MonotoneOperator.isMaximalDualMonotone_toDualOp_iff`,
  `MonotoneOperator.fitzpatrickDual_toDualOp`.
- **Bauschke–Combettes quadratic minorant**:
  `MonotoneOperator.exists_half_norm_add_sq_le_add_half_norm_sq`.
- **Witnesses**: `MonotoneOperator.not_finiteDimensional_lp_two_nat`,
  `MonotoneOperator.exists_infiniteDimensional_isMaximalDualMonotone_fitzpatrickDual`,
  `MonotoneOperator.exists_infiniteDimensional_half_norm_add_sq_le`,
  `MonotoneOperator.exists_isDualMonotone_not_apply_le_fitzpatrickDual`,
  `MonotoneOperator.exists_isProperPotential_not_exists_half_norm_add_sq_le`.

## References

* Mohammad Hossein Alizadeh, *Fitzpatrick function for generalized monotone operators*,
  arXiv:1801.04519 (2018) (source licensed under CC0 1.0).
-/

public section

open ContinuousLinearMap Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Dual Monotone and Maximally Monotone Operators -/

section DualMonotone

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- A set-valued dual operator $T : X \to \mathcal{P}(X^*)$ on a real topological vector space is
*monotone* if $\langle x^* - y^*, x - y \rangle \ge 0$ for all $(x, x^*), (y, y^*) \in
\mathrm{gra}(T)$. -/
@[expose] def IsDualMonotone (T : X → Set (StrongDual ℝ X)) : Prop :=
  ∀ ⦃x : X⦄ ⦃x' : StrongDual ℝ X⦄, x' ∈ T x →
    ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y)

/-- Definitional unfolding of `MonotoneOperator.IsDualMonotone`. -/
theorem isDualMonotone_def (T : X → Set (StrongDual ℝ X)) :
    IsDualMonotone T ↔ ∀ ⦃x : X⦄ ⦃x' : StrongDual ℝ X⦄, x' ∈ T x →
      ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y) :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsDualMonotone`. -/
@[grind =] theorem isDualMonotone_iff {T : X → Set (StrongDual ℝ X)} :
    IsDualMonotone T ↔ ∀ ⦃x : X⦄ ⦃x' : StrongDual ℝ X⦄, x' ∈ T x →
      ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y) :=
  Iff.rfl

/-- A set-valued dual operator $T : X \to \mathcal{P}(X^*)$ is *maximally monotone* if it is
monotone and admits no proper monotone graph extension. -/
@[expose] def IsMaximalDualMonotone (T : X → Set (StrongDual ℝ X)) : Prop :=
  IsDualMonotone T ∧
    ∀ ⦃T' : X → Set (StrongDual ℝ X)⦄, graph T ⊆ graph T' → IsDualMonotone T' → T' = T

/-- Definitional unfolding of `MonotoneOperator.IsMaximalDualMonotone`. -/
theorem isMaximalDualMonotone_def (T : X → Set (StrongDual ℝ X)) :
    IsMaximalDualMonotone T ↔ IsDualMonotone T ∧
      ∀ ⦃T' : X → Set (StrongDual ℝ X)⦄, graph T ⊆ graph T' → IsDualMonotone T' → T' = T :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsMaximalDualMonotone`. -/
@[grind =] theorem isMaximalDualMonotone_iff {T : X → Set (StrongDual ℝ X)} :
    IsMaximalDualMonotone T ↔ IsDualMonotone T ∧
      ∀ ⦃T' : X → Set (StrongDual ℝ X)⦄, graph T ⊆ graph T' → IsDualMonotone T' → T' = T :=
  Iff.rfl

/-- Every maximally monotone dual operator is monotone. -/
theorem IsMaximalDualMonotone.isDualMonotone {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) : IsDualMonotone T :=
  hT.1

/-- Pointwise characterization of maximal monotonicity for $T : X \to \mathcal{P}(X^*)$: $T$ is
maximally monotone iff it is monotone and every pair $(x, x^*) \in X \times X^*$ monotonically
related to $\mathrm{gra}(T)$ satisfies $x^* \in T(x)$. -/
theorem isMaximalDualMonotone_iff_forall_mem {T : X → Set (StrongDual ℝ X)} :
    IsMaximalDualMonotone T ↔
      IsDualMonotone T ∧ ∀ ⦃x : X⦄ ⦃x' : StrongDual ℝ X⦄,
        (∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y)) → x' ∈ T x := by
  rw [isMaximalDualMonotone_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun x x' hrel ↦ ?_⟩
    let T' : X → Set (StrongDual ℝ X) := fun z ↦ T z ∪ {u' | z = x ∧ u' = x'}
    have hsub : graph T ⊆ graph T' := fun p hp ↦ Or.inl hp
    have hm' : IsDualMonotone T' := by
      rintro z₁ z₁' (hz₁ | ⟨h1, h2⟩) z₂ z₂' (hz₂ | ⟨h3, h4⟩)
      · exact hm hz₁ hz₂
      · rw [h3, h4]
        have hsym : (z₁' - x') (z₁ - x) = (x' - z₁') (x - z₁) := by
          simp only [sub_apply, map_sub]; ring
        rw [hsym]; exact hrel hz₁
      · rw [h1, h2]; exact hrel hz₂
      · rw [h1, h2, h3, h4]; simp
    have heq := hmax hsub hm'
    have hx' : x' ∈ T' x := Or.inr ⟨rfl, rfl⟩
    rwa [heq] at hx'
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun T' hsub hm' ↦ ?_⟩
    funext x; ext x'
    exact ⟨fun hx' ↦ hall fun y y' hy ↦
        hm' hx' (mem_graph_iff.mp (hsub (mem_graph_iff (p := (y, y')).mpr hy))),
      fun hx ↦ mem_graph_iff.mp (hsub (mem_graph_iff (p := (x, x')).mpr hx))⟩

/-- Pointwise membership criterion: if $T$ is maximally monotone and $(x, x^*)$ is monotonically
related to every pair in $\mathrm{gra}(T)$, then $x^* \in T(x)$. -/
theorem IsMaximalDualMonotone.mem_of_monotone {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) {x : X} {x' : StrongDual ℝ X}
    (h : ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y)) : x' ∈ T x :=
  (isMaximalDualMonotone_iff_forall_mem.mp hT).2 h

/-- A maximally monotone dual operator $T_1 : X \to \mathcal{P}(X^*)$ cannot be strictly extended by
any monotone dual operator $T_2$: if $T_1(x) \subseteq T_2(x)$ for every $x \in X$, then
$T_1 = T_2$. -/
theorem IsMaximalDualMonotone.eq_of_subset {T₁ T₂ : X → Set (StrongDual ℝ X)}
    (hT₁ : IsMaximalDualMonotone T₁) (hT₂ : IsDualMonotone T₂)
    (hsub : ∀ x, T₁ x ⊆ T₂ x) : T₁ = T₂ := by
  funext x; ext p
  exact ⟨fun hp ↦ hsub x hp, fun hp ↦ hT₁.mem_of_monotone fun _ _ hq ↦ hT₂ hp (hsub _ hq)⟩

/-- Every maximally monotone dual operator $T : X \to \mathcal{P}(X^*)$ has a nonempty graph. -/
theorem IsMaximalDualMonotone.graph_nonempty {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) : (graph T).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : StrongDual ℝ X) ∈ T 0 := hT.mem_of_monotone fun y y' hy ↦
    False.elim (show (y, y') ∈ (∅ : Set (X × StrongDual ℝ X)) from hne ▸ mem_graph_iff.mpr hy)
  exact False.elim (show ((0 : X), (0 : StrongDual ℝ X)) ∈ (∅ : Set (X × StrongDual ℝ X)) from
    hne ▸ mem_graph_iff.mpr h0)

/-- Every monotone dual operator $T : X \to \mathcal{P}(X^*)$ admits a maximally monotone graph
extension $T' : X \to \mathcal{P}(X^*)$ via Zorn's lemma. -/
theorem IsDualMonotone.exists_isMaximalDualMonotone_extension {T : X → Set (StrongDual ℝ X)}
    (hT : IsDualMonotone T) :
    ∃ T' : X → Set (StrongDual ℝ X), graph T ⊆ graph T' ∧ IsMaximalDualMonotone T' := by
  let S : Set (Set (X × StrongDual ℝ X)) :=
    {G | ∀ ⦃p : X × StrongDual ℝ X⦄, p ∈ G → ∀ ⦃q : X × StrongDual ℝ X⦄, q ∈ G →
      0 ≤ (p.2 - q.2) (p.1 - q.1)}
  have hTS : graph T ∈ S := fun p hp q hq ↦
    isDualMonotone_iff.mp hT (mem_graph_iff.mp hp) (mem_graph_iff.mp hq)
  obtain ⟨M, hTM, hM⟩ := zorn_subset_nonempty S (fun c hcs hc _ ↦ by
    refine ⟨⋃₀ c, fun p hp q hq ↦ ?_, fun G hG ↦ Set.subset_sUnion_of_mem hG⟩
    rcases Set.mem_sUnion.mp hp with ⟨G₁, hG₁, hp₁⟩
    rcases Set.mem_sUnion.mp hq with ⟨G₂, hG₂, hq₂⟩
    rcases hc.total hG₁ hG₂ with h12 | h21
    · exact hcs hG₂ (h12 hp₁) hq₂
    · exact hcs hG₁ hp₁ (h21 hq₂)) (graph T) hTS
  let T' : X → Set (StrongDual ℝ X) := fun x ↦ {x' | (x, x') ∈ M}
  have hgra : graph T' = M := by ext ⟨x, x'⟩; simp [T', mem_graph_iff]
  refine ⟨T', hgra ▸ hTM, isMaximalDualMonotone_iff.mpr ⟨fun x x' hx y y' hy ↦ hM.prop hx hy,
    fun T'' hsub hm'' ↦ ?_⟩⟩
  have hT''S : graph T'' ∈ S := fun p hp q hq ↦
    isDualMonotone_iff.mp hm'' (mem_graph_iff.mp hp) (mem_graph_iff.mp hq)
  have heq : M = graph T'' := hM.eq_of_subset hT''S (hgra ▸ hsub)
  funext x; ext x'
  exact ⟨fun hx'' ↦ by change (x, x') ∈ M; rw [heq]; exact mem_graph_iff.mpr hx'',
    fun hx' ↦ mem_graph_iff.mp (hsub (mem_graph_iff (p := (x, x')).mpr hx'))⟩

/-- Single-valued maximal monotonicity criterion: `ofFun A` is maximally dual monotone iff `ofFun A`
is dual monotone and any `(v, w)` satisfying `0 ≤ (A u - w) (u - v)` for all `u` has `w = A v`. -/
theorem isMaximalDualMonotone_ofFun_iff {A : X → StrongDual ℝ X} :
    IsMaximalDualMonotone (ofFun A) ↔
      IsDualMonotone (ofFun A) ∧
        ∀ ⦃v : X⦄ ⦃w : StrongDual ℝ X⦄, (∀ u : X, 0 ≤ (A u - w) (u - v)) → w = A v := by
  rw [isMaximalDualMonotone_iff_forall_mem]
  refine and_congr_right fun _ ↦ ⟨fun h v w hvw ↦ ?_, fun h v w hvw ↦ ?_⟩
  · refine mem_ofFun_iff.mp (h fun u y hy ↦ ?_)
    rw [mem_ofFun_iff.mp hy]
    have hsym : (w - A u) (v - u) = (A u - w) (u - v) := by
      simp only [sub_apply, map_sub]; ring
    rw [hsym]; exact hvw u
  · rw [mem_ofFun_iff]
    refine h fun u ↦ ?_
    have hsym : (A u - w) (u - v) = (w - A u) (v - u) := by
      simp only [sub_apply, map_sub]; ring
    rw [hsym]; exact hvw (mem_ofFun_iff.mpr rfl)

/-- Maximality extraction for a maximally dual monotone single-valued operator `ofFun A`. -/
theorem IsMaximalDualMonotone.eq_of_forall_nonneg_ofFun {A : X → StrongDual ℝ X}
    (hA : IsMaximalDualMonotone (ofFun A)) {v : X} {w : StrongDual ℝ X}
    (h : ∀ u : X, 0 ≤ (A u - w) (u - v)) : w = A v :=
  (isMaximalDualMonotone_ofFun_iff.mp hA).2 h

end DualMonotone

section SingleValuedDualBridge

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Monotonicity of `ofFun A : X → Set (StrongDual ℝ X)` agrees with
`MonotoneOperator.IsMonotone A`. -/
theorem isDualMonotone_ofFun_iff_isMonotone {A : X → StrongDual ℝ X} :
    IsDualMonotone (ofFun A) ↔ IsMonotone A := by
  simp only [isDualMonotone_iff, isMonotone_iff, mem_ofFun_iff]
  exact ⟨fun h x y ↦ h rfl rfl, fun h _ _ ha _ _ hc ↦ ha ▸ hc ▸ h _ _⟩

end SingleValuedDualBridge

/-! ### Banach-Space Fitzpatrick Function -/

section FitzpatrickDual

private lemma ereal_coe_sub_le_comm (r : ℝ) (a b : EReal) :
    ((r : EReal) - b ≤ a) ↔ ((r : EReal) - a ≤ b) := by
  cases a using EReal.rec <;> cases b using EReal.rec <;>
    simp [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, add_comm]

private lemma ereal_iSup_coe_sub {ι : Type*} (P : ι → Prop) (r : ℝ) (g : ι → ℝ) :
    (⨆ (i : ι) (_ : P i), ((r - g i : ℝ) : EReal)) =
      (r : EReal) - ⨅ (i : ι) (_ : P i), ((g i : ℝ) : EReal) := by
  have hle (a : EReal) :
      (⨆ (i : ι) (_ : P i), ((r - g i : ℝ) : EReal)) ≤ a ↔
        (r : EReal) - (⨅ (i : ι) (_ : P i), ((g i : ℝ) : EReal)) ≤ a := by
    simp only [iSup_le_iff, ereal_coe_sub_le_comm, le_iInf_iff]
    exact ⟨fun h i hi ↦ (ereal_coe_sub_le_comm r a (g i)).mp (by simpa using h i hi),
      fun h i hi ↦ by simpa using (ereal_coe_sub_le_comm r a (g i)).mpr (h i hi)⟩
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

section NormedPairing

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **Banach-space Fitzpatrick function**
$F_T(x, x^*) = \sup_{(y, y^*) \in \mathrm{gra}(T)} (\langle x^*, y \rangle + \langle y^*, x \rangle
- \langle y^*, y \rangle)$ of a set-valued dual operator $T : X \to \mathcal{P}(X^*)$. -/
@[expose] noncomputable def fitzpatrickDual (T : X → Set (StrongDual ℝ X))
    (x : X) (x' : StrongDual ℝ X) : EReal :=
  ⨆ (p : X × StrongDual ℝ X) (_ : p ∈ graph T), ((x' p.1 + p.2 x - p.2 p.1 : ℝ) : EReal)

/-- Definitional unfolding of `MonotoneOperator.fitzpatrickDual`. -/
theorem fitzpatrickDual_def (T : X → Set (StrongDual ℝ X)) (x : X) (x' : StrongDual ℝ X) :
    fitzpatrickDual T x x' =
      ⨆ (p : X × StrongDual ℝ X) (_ : p ∈ graph T), ((x' p.1 + p.2 x - p.2 p.1 : ℝ) : EReal) :=
  rfl

/-- Uncurried supremum formula for `MonotoneOperator.fitzpatrickDual`. -/
theorem fitzpatrickDual_apply (T : X → Set (StrongDual ℝ X)) (x : X) (x' : StrongDual ℝ X) :
    fitzpatrickDual T x x' =
      ⨆ (y : X) (y' : StrongDual ℝ X) (_ : y' ∈ T y), ((x' y + y' x - y' y : ℝ) : EReal) := by
  simp only [fitzpatrickDual_def, mem_graph_iff]; exact iSup_prod

/-- Upper-bound characterization of `MonotoneOperator.fitzpatrickDual`. -/
theorem fitzpatrickDual_le_iff {T : X → Set (StrongDual ℝ X)} {x : X} {x' : StrongDual ℝ X}
    {a : EReal} :
    fitzpatrickDual T x x' ≤ a ↔
      ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → ((x' y + y' x - y' y : ℝ) : EReal) ≤ a := by
  simp only [fitzpatrickDual_apply, iSup_le_iff]

/-- Every graph pair $(y, y^*) \in \mathrm{gra}(T)$ yields a lower bound on
`fitzpatrickDual T x x'`. -/
theorem le_fitzpatrickDual {T : X → Set (StrongDual ℝ X)} {x : X} {x' : StrongDual ℝ X}
    {y : X} {y' : StrongDual ℝ X} (hy : y' ∈ T y) :
    ((x' y + y' x - y' y : ℝ) : EReal) ≤ fitzpatrickDual T x x' :=
  fitzpatrickDual_le_iff.mp le_rfl hy

/-- The Banach-space Fitzpatrick function is monotone with respect to graph inclusion. -/
theorem fitzpatrickDual_mono {T S : X → Set (StrongDual ℝ X)} (hTS : graph T ⊆ graph S)
    (x : X) (x' : StrongDual ℝ X) :
    fitzpatrickDual T x x' ≤ fitzpatrickDual S x x' :=
  fitzpatrickDual_le_iff.mpr fun y y' hy ↦
    le_fitzpatrickDual (mem_graph_iff.mp (hTS (mem_graph_iff (p := (y, y')).mpr hy)))

/-- `fitzpatrickDual T x x'` equals `⊥` if and only if `graph T` is empty. -/
theorem fitzpatrickDual_eq_bot_iff {T : X → Set (StrongDual ℝ X)} {x : X} {x' : StrongDual ℝ X} :
    fitzpatrickDual T x x' = ⊥ ↔ graph T = ∅ := by
  rw [← le_bot_iff, fitzpatrickDual_le_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h p hp ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (h (mem_graph_iff.mp hp))),
    fun h y y' hy ↦ absurd (mem_graph_iff.mpr hy) (h (y, y'))⟩

/-- Whenever $\mathrm{gra}(T)$ is nonempty, $F_T(x, x^*) \neq \bot$. -/
theorem fitzpatrickDual_ne_bot {T : X → Set (StrongDual ℝ X)} (hT : (graph T).Nonempty)
    (x : X) (x' : StrongDual ℝ X) : fitzpatrickDual T x x' ≠ ⊥ := by
  rw [ne_eq, fitzpatrickDual_eq_bot_iff]; exact hT.ne_empty

/-- The Fitzpatrick function of the empty-graph dual operator is identically `⊥`. -/
@[simp] theorem fitzpatrickDual_empty (x : X) (x' : StrongDual ℝ X) :
    fitzpatrickDual (fun _ : X ↦ (∅ : Set (StrongDual ℝ X))) x x' = ⊥ :=
  fitzpatrickDual_eq_bot_iff.mpr (by ext p; simp)

private lemma dual_fitzpatrick_identity (x : X) (x' : StrongDual ℝ X)
    (y : X) (y' : StrongDual ℝ X) :
    x' y + y' x - y' y = x' x - (y' - x') (y - x) := by
  simp only [sub_apply, map_sub]; ring

private lemma dual_pairing_sub_comm (x : X) (x' : StrongDual ℝ X)
    (y : X) (y' : StrongDual ℝ X) :
    (y' - x') (y - x) = (x' - y') (x - y) := by
  simp only [sub_apply, map_sub]; ring

/-- Extended-real infimum identity for the Banach-space Fitzpatrick function:
$F_T(x, x^*) = \langle x^*, x \rangle - \inf_{(y, y^*) \in \mathrm{gra}(T)}
\langle y^* - x^*, y - x \rangle$. -/
theorem fitzpatrickDual_eq_sub_iInf (T : X → Set (StrongDual ℝ X)) (x : X) (x' : StrongDual ℝ X) :
    fitzpatrickDual T x x' = ((x' x : ℝ) : EReal) -
      ⨅ (p : X × StrongDual ℝ X) (_ : p ∈ graph T), (((p.2 - x') (p.1 - x) : ℝ) : EReal) := by
  rw [fitzpatrickDual_def, ← ereal_iSup_coe_sub (· ∈ graph T) (x' x) (fun p ↦ (p.2 - x') (p.1 - x))]
  exact iSup_congr fun p ↦ iSup_congr fun _ ↦
    congrArg Real.toEReal (dual_fitzpatrick_identity x x' p.1 p.2)

/-- The real epigraph of $F_T$ is convex in $(X \times X^*) \times \mathbb{R}$. -/
theorem convex_epigraph_fitzpatrickDual (T : X → Set (StrongDual ℝ X)) :
    Convex ℝ {q : (X × StrongDual ℝ X) × ℝ | fitzpatrickDual T q.1.1 q.1.2 ≤ q.2} := by
  rintro ⟨⟨x₁, x₁'⟩, r₁⟩ h₁ ⟨⟨x₂, x₂'⟩, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  refine fitzpatrickDual_le_iff.mpr fun y y' hy ↦ EReal.coe_le_coe_iff.mpr ?_
  have hr₁ := mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.mp ((le_fitzpatrickDual hy).trans h₁)) ha
  have hr₂ := mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.mp ((le_fitzpatrickDual hy).trans h₂)) hb
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  have hyy : (a + b) * (y' y) = y' y := by rw [hab, one_mul]
  linarith

/-- The effective domain $\{(x, x^*) \in X \times X^* \mid F_T(x, x^*) \neq \top\}$ is convex. -/
theorem convex_effectiveDomain_fitzpatrickDual (T : X → Set (StrongDual ℝ X)) :
    Convex ℝ {p : X × StrongDual ℝ X | fitzpatrickDual T p.1 p.2 ≠ ⊤} := by
  rintro ⟨x₁, x₁'⟩ h₁ ⟨x₂, x₂'⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₂ ⊢
  rcases (graph T).eq_empty_or_nonempty with hemp | hne
  · rw [fitzpatrickDual_eq_bot_iff.mpr hemp]; exact bot_ne_top
  · have hb₁ : fitzpatrickDual T x₁ x₁' ≠ ⊥ := fitzpatrickDual_ne_bot hne x₁ x₁'
    have hb₂ : fitzpatrickDual T x₂ x₂' ≠ ⊥ := fitzpatrickDual_ne_bot hne x₂ x₂'
    have hepi := convex_epigraph_fitzpatrickDual T
      (x := ((x₁, x₁'), (fitzpatrickDual T x₁ x₁').toReal))
      (by simp [EReal.coe_toReal h₁ hb₁])
      (y := ((x₂, x₂'), (fitzpatrickDual T x₂ x₂').toReal))
      (by simp [EReal.coe_toReal h₂ hb₂]) ha hb hab
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hepi

/-- $F_T$ is lower semicontinuous with respect to the product of the norm topology on $X$ and the
weak-$*$ topology on $X^*$. -/
theorem lowerSemicontinuous_fitzpatrickDual_weakDual (T : X → Set (StrongDual ℝ X)) :
    LowerSemicontinuous
      (fun p : X × WeakDual ℝ X ↦ fitzpatrickDual T p.1 (WeakDual.toStrongDual p.2)) := by
  let g : graph T → X × WeakDual ℝ X → EReal := fun q p ↦
    (((WeakDual.toStrongDual p.2) q.val.1 + q.val.2 p.1 - q.val.2 q.val.1 : ℝ) : EReal)
  have heq : (fun p : X × WeakDual ℝ X ↦ fitzpatrickDual T p.1 (WeakDual.toStrongDual p.2)) =
      fun p ↦ ⨆ q : graph T, g q p := by
    funext p
    exact le_antisymm
      (fitzpatrickDual_le_iff.mpr fun y y' hy ↦
        le_iSup (fun q : graph T ↦ g q p) ⟨(y, y'), mem_graph_iff.mpr hy⟩)
      (iSup_le fun q ↦ le_fitzpatrickDual (mem_graph_iff.mp q.property))
  rw [heq]
  refine lowerSemicontinuous_iSup fun q ↦ (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
  have heval : Continuous (fun p : X × WeakDual ℝ X ↦ (WeakDual.toStrongDual p.2) q.val.1) :=
    WeakDual.continuous_eval continuous_snd q.val.1
  exact (heval.add (q.val.2.continuous.comp continuous_fst)).sub continuous_const

/-- $F_T : X \times X^* \to \overline{\mathbb{R}}$ is lower semicontinuous with respect to the
product norm topology on $X \times X^*$. -/
theorem lowerSemicontinuous_fitzpatrickDual (T : X → Set (StrongDual ℝ X)) :
    LowerSemicontinuous (fun p : X × StrongDual ℝ X ↦ fitzpatrickDual T p.1 p.2) := by
  let g : graph T → X × StrongDual ℝ X → EReal := fun q p ↦
    ((p.2 q.val.1 + q.val.2 p.1 - q.val.2 q.val.1 : ℝ) : EReal)
  have heq : (fun p : X × StrongDual ℝ X ↦ fitzpatrickDual T p.1 p.2) =
      fun p ↦ ⨆ q : graph T, g q p := by
    funext p
    exact le_antisymm
      (fitzpatrickDual_le_iff.mpr fun y y' hy ↦
        le_iSup (fun q : graph T ↦ g q p) ⟨(y, y'), mem_graph_iff.mpr hy⟩)
      (iSup_le fun q ↦ le_fitzpatrickDual (mem_graph_iff.mp q.property))
  rw [heq]
  refine lowerSemicontinuous_iSup fun q ↦ (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
  have heval : Continuous (fun p : X × StrongDual ℝ X ↦ p.2 q.val.1) :=
    (ContinuousLinearMap.apply ℝ ℝ q.val.1).continuous.comp continuous_snd
  exact (heval.add (q.val.2.continuous.comp continuous_fst)).sub continuous_const

/-- $F_T(x, x^*) \le \langle x^*, x \rangle$ if and only if $(x, x^*)$ is monotonically related to
every pair in $\mathrm{gra}(T)$. -/
theorem fitzpatrickDual_le_apply_iff {T : X → Set (StrongDual ℝ X)} {x : X}
    {x' : StrongDual ℝ X} :
    fitzpatrickDual T x x' ≤ ((x' x : ℝ) : EReal) ↔
      ∀ ⦃y : X⦄ ⦃y' : StrongDual ℝ X⦄, y' ∈ T y → 0 ≤ (x' - y') (x - y) := by
  rw [fitzpatrickDual_le_iff]
  refine ⟨fun h y y' hy ↦ ?_, fun h y y' hy ↦ EReal.coe_le_coe_iff.mpr ?_⟩
  · have hle := EReal.coe_le_coe_iff.mp (h hy)
    rw [dual_fitzpatrick_identity, dual_pairing_sub_comm] at hle; linarith
  · rw [dual_fitzpatrick_identity, dual_pairing_sub_comm]; linarith [h hy]

/-- For a monotone dual operator $T$, $F_T(x, x^*) = \langle x^*, x \rangle$ whenever
$x^* \in T(x)$. -/
theorem IsDualMonotone.fitzpatrickDual_eq_apply_of_mem {T : X → Set (StrongDual ℝ X)}
    (hT : IsDualMonotone T) {x : X} {x' : StrongDual ℝ X} (hx : x' ∈ T x) :
    fitzpatrickDual T x x' = ((x' x : ℝ) : EReal) :=
  le_antisymm (fitzpatrickDual_le_apply_iff.mpr fun _ _ hy ↦ hT hx hy)
    (by simpa only [add_sub_cancel_right] using
      le_fitzpatrickDual (T := T) (x := x) (x' := x') hx)

/-- **Fitzpatrick inequality on normed spaces**: for maximally monotone $T : X \to
\mathcal{P}(X^*)$, $\langle x^*, x \rangle \le F_T(x, x^*)$ for all $(x, x^*) \in X \times X^*$. -/
theorem IsMaximalDualMonotone.apply_le_fitzpatrickDual {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) (x : X) (x' : StrongDual ℝ X) :
    ((x' x : ℝ) : EReal) ≤ fitzpatrickDual T x x' := by
  by_contra hlt
  exact hlt (le_of_eq (hT.isDualMonotone.fitzpatrickDual_eq_apply_of_mem
    (hT.mem_of_monotone (fitzpatrickDual_le_apply_iff.mp (le_of_not_ge hlt)))).symm)

/-- For maximally monotone $T$, $F_T(x, x^*) \le \langle x^*, x \rangle$ iff $x^* \in T(x)$. -/
theorem IsMaximalDualMonotone.fitzpatrickDual_le_apply_iff {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) {x : X} {x' : StrongDual ℝ X} :
    fitzpatrickDual T x x' ≤ ((x' x : ℝ) : EReal) ↔ x' ∈ T x :=
  ⟨fun h ↦ hT.mem_of_monotone (MonotoneOperator.fitzpatrickDual_le_apply_iff.mp h),
    fun hx ↦ le_of_eq (hT.isDualMonotone.fitzpatrickDual_eq_apply_of_mem hx)⟩

/-- **Fitzpatrick graph characterization on normed spaces**: for maximally monotone $T$,
$F_T(x, x^*) = \langle x^*, x \rangle$ iff $x^* \in T(x)$. -/
theorem IsMaximalDualMonotone.fitzpatrickDual_eq_apply_iff {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) {x : X} {x' : StrongDual ℝ X} :
    fitzpatrickDual T x x' = ((x' x : ℝ) : EReal) ↔ x' ∈ T x :=
  ⟨fun h ↦ (hT.fitzpatrickDual_le_apply_iff).mp h.le,
    fun hx ↦ hT.isDualMonotone.fitzpatrickDual_eq_apply_of_mem hx⟩

/-- For maximally monotone $T$, whenever $x^* \notin T(x)$ one has the strict inequality
$\langle x^*, x \rangle < F_T(x, x^*)$. -/
theorem IsMaximalDualMonotone.lt_fitzpatrickDual_of_notMem {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalDualMonotone T) {x : X} {x' : StrongDual ℝ X} (hx : x' ∉ T x) :
    ((x' x : ℝ) : EReal) < fitzpatrickDual T x x' :=
  lt_of_le_of_ne (hT.apply_le_fitzpatrickDual x x') fun heq ↦
    hx (hT.fitzpatrickDual_eq_apply_iff.mp heq.symm)

end NormedPairing

section InnerProductInfimum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real infimum identity for the Hilbert-space Fitzpatrick function:
$F_A(x, u) = \langle u, x \rangle - \inf_{(y, y^*) \in \mathrm{gra}(A)}
\langle y^* - u, y - x \rangle$. -/
theorem fitzpatrick_eq_sub_iInf (A : H → Set H) (x u : H) :
    fitzpatrick A x u = ((⟪u, x⟫_ℝ : ℝ) : EReal) -
      ⨅ (p : H × H) (_ : p ∈ graph A), ((⟪p.2 - u, p.1 - x⟫_ℝ : ℝ) : EReal) := by
  have hid (y v : H) : ⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ = ⟪u, x⟫_ℝ - ⟪v - u, y - x⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v y, real_inner_comm v x, real_inner_comm u y]; ring
  rw [fitzpatrick_def, ← ereal_iSup_coe_sub (· ∈ graph A) ⟪u, x⟫_ℝ (fun p ↦ ⟪p.2 - u, p.1 - x⟫_ℝ)]
  exact iSup_congr fun p ↦ iSup_congr fun _ ↦ congrArg Real.toEReal (hid p.1 p.2)

end InnerProductInfimum

end FitzpatrickDual

/-! ### Fréchet–Riesz Bridge on Real Hilbert Spaces -/

section FrechetRieszBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pushforward $A^\flat(x) = \Phi(A(x)) \subseteq H^*$ of a set-valued operator $A : H \to
\mathcal{P}(H)$ on a real Hilbert space along the Fréchet–Riesz isometric isomorphism
$\Phi = \mathrm{toDual}\,\mathbb{R}\,H$. -/
@[expose] noncomputable def toDualOp (A : H → Set H) (x : H) : Set (StrongDual ℝ H) :=
  (InnerProductSpace.toDual ℝ H) '' A x

/-- Definitional unfolding of `MonotoneOperator.toDualOp`. -/
theorem toDualOp_def (A : H → Set H) (x : H) :
    toDualOp A x = (InnerProductSpace.toDual ℝ H) '' A x :=
  rfl

/-- Membership of a Fréchet–Riesz dual functional in `toDualOp A x`. -/
@[simp, grind =] theorem mem_toDualOp_iff {A : H → Set H} {x u : H} :
    InnerProductSpace.toDual ℝ H u ∈ toDualOp A x ↔ u ∈ A x :=
  (InnerProductSpace.toDual ℝ H).injective.mem_set_image

/-- The effective domain of `toDualOp A` coincides with `effectiveDomain A`. -/
@[simp] theorem effectiveDomain_toDualOp (A : H → Set H) :
    effectiveDomain (toDualOp A) = effectiveDomain A := by
  ext x; simp [effectiveDomain_def, toDualOp_def]

/-- The graph of `toDualOp A` is the image of `graph A` under $\mathrm{id} \times \Phi$. -/
theorem graph_toDualOp (A : H → Set H) :
    graph (toDualOp A) = Prod.map id (InnerProductSpace.toDual ℝ H) '' graph A := by
  ext ⟨x, x'⟩
  simp only [mem_graph_iff, toDualOp_def, Set.mem_image, Prod.ext_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨(x, u), hu, rfl, heq⟩,
    fun ⟨⟨y, u⟩, hu, hyx, heq⟩ ↦ ⟨u, hyx ▸ hu, heq⟩⟩

private lemma toDual_sub_apply_sub (x y u v : H) :
    (InnerProductSpace.toDual ℝ H u - InnerProductSpace.toDual ℝ H v) (x - y) =
      ⟪x - y, u - v⟫_ℝ := by
  rw [sub_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← inner_sub_left, real_inner_comm]

/-- Pushing forward along Fréchet–Riesz preserves and reflects monotonicity. -/
@[simp] theorem isDualMonotone_toDualOp_iff {A : H → Set H} :
    IsDualMonotone (toDualOp A) ↔ IsSetMonotone A := by
  rw [isDualMonotone_iff, isSetMonotone_iff]
  constructor
  · intro h x y u v hu hv
    rw [← toDual_sub_apply_sub]
    exact h (mem_toDualOp_iff.mpr hu) (mem_toDualOp_iff.mpr hv)
  · rintro h x _ ⟨u, hu, rfl⟩ y _ ⟨v, hv, rfl⟩
    rw [toDual_sub_apply_sub]
    exact h hu hv

/-- Pushing forward along Fréchet–Riesz preserves and reflects maximal monotonicity. -/
@[simp] theorem isMaximalDualMonotone_toDualOp_iff {A : H → Set H} :
    IsMaximalDualMonotone (toDualOp A) ↔ IsMaximalMonotone A := by
  rw [isMaximalDualMonotone_iff_forall_mem, isMaximalMonotone_iff, isDualMonotone_toDualOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x u hrel ↦ ?_, fun h x x' hrel ↦ ?_⟩
  · refine mem_toDualOp_iff.mp (h fun y y' hy' ↦ ?_)
    rcases hy' with ⟨v, hv, rfl⟩
    rw [toDual_sub_apply_sub]; exact hrel hv
  · let u : H := (InnerProductSpace.toDual ℝ H).symm x'
    have hx' : x' = InnerProductSpace.toDual ℝ H u :=
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply x').symm
    rw [hx'] at hrel ⊢
    rw [mem_toDualOp_iff]
    refine h x u fun y v hv ↦ ?_
    rw [← toDual_sub_apply_sub]
    exact hrel (mem_toDualOp_iff.mpr hv)

/-- Pushing forward along Fréchet–Riesz preserves Fitzpatrick values:
$F_{A^\flat}(x, \Phi(u)) = F_A(x, u)$. -/
@[simp] theorem fitzpatrickDual_toDualOp (A : H → Set H) (x u : H) :
    fitzpatrickDual (toDualOp A) x (InnerProductSpace.toDual ℝ H u) = fitzpatrick A x u := by
  have hterm (y v : H) :
      (InnerProductSpace.toDual ℝ H u) y + (InnerProductSpace.toDual ℝ H v) x -
        (InnerProductSpace.toDual ℝ H v) y = ⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ := by
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm u y, real_inner_comm v x,
      real_inner_comm v y]
    ring
  refine le_antisymm (fitzpatrickDual_le_iff.mpr ?_) (fitzpatrick_le_iff.mpr fun y v hv ↦ ?_)
  · rintro y _ ⟨v, hv, rfl⟩
    rw [hterm]; exact le_fitzpatrick hv
  · rw [← hterm]
    exact le_fitzpatrickDual (mem_toDualOp_iff.mpr hv)

end FrechetRieszBridge

/-! ### Bauschke–Combettes Quadratic Minorant Theorem -/

section QuadraticMinorant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Bauschke–Combettes quadratic minorant theorem**: if $f : H \to \overline{\mathbb{R}}$ on a
real Hilbert space $H$ is proper, has convex real epigraph, is lower semicontinuous, and satisfies
$0 \le f(x) + \frac{1}{2}\|x\|^2$ for all $x \in H$, then there exists $x^* \in H$ such that
$\frac{1}{2}\|x + x^*\|^2 \le f(x) + \frac{1}{2}\|x\|^2$ for all $x \in H$. -/
theorem exists_half_norm_add_sq_le_add_half_norm_sq {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f)
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous f)
    (hnonneg : ∀ x : H, (0 : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) :
    ∃ x' : H, ∀ x : H,
      ((1 / 2 * ‖x + x'‖ ^ 2 : ℝ) : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  let fs : H → EReal := TauCeti.fenchelConjugate (innerₗ H) f
  obtain ⟨hfs, hconvs, hlscs⟩ :=
    VariationalAnalysis.fenchelConjugate_innerₗ_regularity hf hconv hlsc
  have he1_nn_ereal : (0 : EReal) ≤ TauCeti.moreauYosida f 1 0 := by
    refine TauCeti.le_moreauYosida_iff.mpr fun y _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one (0 : H) y, dist_zero_left]
    simpa [div_eq_inv_mul] using hnonneg y
  have he1_nn : 0 ≤ (TauCeti.moreauYosida f 1 0).toReal := by
    simpa using EReal.toReal_le_toReal he1_nn_ereal EReal.zero_ne_bot
      (VariationalAnalysis.moreauYosida_ne_top hf zero_lt_one 0)
  have hmoreau := VariationalAnalysis.toReal_moreauYosida_add_fenchelConjugate_one hf hconv hlsc 0
  rw [norm_zero, sq, zero_mul, zero_div] at hmoreau
  let x' : H := VariationalAnalysis.proximalOp fs 1 0
  have hx'_att := VariationalAnalysis.toReal_moreauYosida_eq hfs hconvs hlscs zero_lt_one 0
  have hx'_bound : (fs x').toReal ≤ -(1 / 2 * ‖x'‖ ^ 2) := by
    have hnorm : ‖(0 : H) - x'‖ ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = 1 / 2 * ‖x'‖ ^ 2 := by
      rw [zero_sub, norm_neg, NNReal.coe_one]; ring
    rw [hnorm] at hx'_att
    change _ + (TauCeti.moreauYosida fs 1 0).toReal = 0 at hmoreau
    change _ = (fs x').toReal + 1 / 2 * ‖x'‖ ^ 2 at hx'_att
    linarith
  have hx'_top : fs x' ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hfs hconvs hlscs zero_lt_one 0
  refine ⟨x', fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hfy : ⟪x, x'⟫_ℝ ≤ (f x).toReal + (fs x').toReal := by
      simpa only [innerₗ_apply_apply] using
        TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_top hx'_top
    have hquad : 1 / 2 * ‖x + x'‖ ^ 2 ≤ (f x).toReal + 1 / 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real x x']; linarith
    rw [← EReal.coe_toReal hx_top (hf.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hquad

end QuadraticMinorant

/-! ### Infinite-Dimensional Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- The real Hilbert sequence space $\ell^2(\mathbb{N})$ is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_lp_two_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    refine ⟨fun n ↦ by rw [lp.norm_single (by norm_num), norm_one], fun m n hmn ↦ ?_⟩
    dsimp only
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

private lemma lp_single_zero_ne_zero :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ≠ 0 := by
  intro h
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h
  simp [Pi.single_eq_same] at h0

private lemma lp_single_one_ne_zero_coord :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) ≠ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) := by
  intro h
  have h0 : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)) 0 =
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h
  simp at h0

/-- Genuine infinite-dimensional witness on $\ell^2(\mathbb{N})$ (`¬ FiniteDimensional`) for
`IsMaximalDualMonotone` and `fitzpatrickDual`, exhibiting both an on-graph pair where
$F_T(x, x^*) = \langle x^*, x \rangle$ and an off-graph pair where
$\langle y^*, x \rangle < F_T(x, y^*) < \top$. -/
theorem exists_infiniteDimensional_isMaximalDualMonotone_fitzpatrickDual :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 → Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
        (x : lp (fun _ : ℕ ↦ ℝ) 2)
        (x' y' : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
        IsMaximalDualMonotone T ∧ x ≠ 0 ∧
          x' ∈ T x ∧ fitzpatrickDual T x x' = ((x' x : ℝ) : EReal) ∧
          y' ∉ T x ∧ ((y' x : ℝ) : EReal) < fitzpatrickDual T x y' ∧
          fitzpatrickDual T x y' ≠ ⊤ := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H₂ := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let e₁ : H₂ := lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)
  let T : H₂ → Set (StrongDual ℝ H₂) := toDualOp (ofFun (id : H₂ → H₂))
  let x' : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ e₀
  let y' : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ e₁
  have hmax : IsMaximalDualMonotone T :=
    isMaximalDualMonotone_toDualOp_iff.mpr isMaximalMonotone_ofFun_id
  have hx_mem : x' ∈ T e₀ := mem_toDualOp_iff.mpr rfl
  have hy_notMem : y' ∉ T e₀ := by
    rw [mem_toDualOp_iff, mem_ofFun_iff]; exact lp_single_one_ne_zero_coord
  have hfin_val : fitzpatrickDual T e₀ y' ≠ ⊤ := by
    rw [fitzpatrickDual_toDualOp]
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (1 / 4 * ‖e₀ + e₁‖ ^ 2)) ?_
    refine fitzpatrick_le_iff.mpr fun y v hv ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_ofFun_iff] at hv; rw [hv, id_eq]
    have hsq : 0 ≤ ‖y - (1 / 2 : ℝ) • (e₀ + e₁)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_right, inner_add_right, real_inner_comm e₀ y] at hsq
    rw [real_inner_self_eq_norm_sq y]; linarith
  exact ⟨not_finiteDimensional_lp_two_nat, T, e₀, x', y', hmax, lp_single_zero_ne_zero,
    hx_mem, hmax.isDualMonotone.fitzpatrickDual_eq_apply_of_mem hx_mem,
    hy_notMem, hmax.lt_fitzpatrickDual_of_notMem hy_notMem, hfin_val⟩

/-- Genuine infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ for
`exists_half_norm_add_sq_le_add_half_norm_sq` using the nonsmooth norm potential
$f(x) = \|x\|$. -/
theorem exists_infiniteDimensional_half_norm_add_sq_le :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal,
        VariationalAnalysis.IsProperPotential f ∧
          Convex ℝ {q : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | f q.1 ≤ q.2} ∧
          LowerSemicontinuous f ∧
          (∀ x, (0 : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) ∧
          ∃ x' : lp (fun _ : ℕ ↦ ℝ) 2, ∀ x,
            ((1 / 2 * ‖x + x'‖ ^ 2 : ℝ) : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  let f : H₂ → EReal := fun x ↦ ((‖x‖ : ℝ) : EReal)
  have hf : VariationalAnalysis.IsProperPotential f :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2} := by
    have hc : ConvexOn ℝ Set.univ (fun z : H₂ ↦ ‖z‖) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
      (norm_add_le _ _).trans_eq <| by
        simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
    convert hc.convex_epigraph using 1; ext ⟨z, r⟩; simp [f, EReal.coe_le_coe_iff]
  have hlsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.mpr continuous_norm).lowerSemicontinuous
  have hnn : ∀ x : H₂, (0 : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := fun x ↦ by
    dsimp only [f]; rw [← EReal.coe_add]
    exact EReal.coe_nonneg.mpr (by positivity)
  exact ⟨not_finiteDimensional_lp_two_nat, f, hf, hconv, hlsc, hnn,
    exists_half_norm_add_sq_le_add_half_norm_sq hf hconv hlsc hnn⟩

/-- Sharpness of maximality in `IsMaximalDualMonotone.apply_le_fitzpatrickDual`: on
$\ell^2(\mathbb{N})$, there exists a monotone dual operator $T$ with nonempty graph that is not
maximally monotone and violates $\langle x^*, x \rangle \le F_T(x, x^*)$. -/
theorem exists_isDualMonotone_not_apply_le_fitzpatrickDual :
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 → Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
      (x : lp (fun _ : ℕ ↦ ℝ) 2) (x' : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      (graph T).Nonempty ∧ IsDualMonotone T ∧ ¬ IsMaximalDualMonotone T ∧
        fitzpatrickDual T x x' < ((x' x : ℝ) : EReal) := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  let T : H₂ → Set (StrongDual ℝ H₂) := fun y ↦ {y' | y = 0 ∧ y' = 0}
  let e₀ : H₂ := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let x' : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ e₀
  have hne : (graph T).Nonempty := ⟨(0, 0), mem_graph_iff.mpr ⟨rfl, rfl⟩⟩
  have hmono : IsDualMonotone T := by
    rintro _ _ ⟨rfl, rfl⟩ _ _ ⟨rfl, rfl⟩; simp
  have hval : fitzpatrickDual T e₀ x' = (0 : EReal) := by
    refine le_antisymm (fitzpatrickDual_le_iff.mpr ?_) ?_
    · rintro _ _ ⟨rfl, rfl⟩; simp
    · simpa using le_fitzpatrickDual (T := T) (x := e₀) (x' := x') (y := 0) (y' := 0) ⟨rfl, rfl⟩
  have hx'_e₀ : x' e₀ = 1 := by
    change ⟪e₀, e₀⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num), norm_one, one_pow]
  have hlt : fitzpatrickDual T e₀ x' < ((x' e₀ : ℝ) : EReal) := by
    rw [hval, hx'_e₀]; exact EReal.coe_pos.mpr zero_lt_one
  exact ⟨T, e₀, x', hne, hmono,
    fun hmax ↦ not_le_of_gt hlt (hmax.apply_le_fitzpatrickDual e₀ x'), hlt⟩

/-- Sharpness of the nonnegativity hypothesis in `exists_half_norm_add_sq_le_add_half_norm_sq`: on
any real inner product space $H$, the constant potential $f \equiv -1$ is proper, convex, and lower
semicontinuous, yet admits no $x^* \in H$ satisfying
$\frac{1}{2}\|x + x^*\|^2 \le f(x) + \frac{1}{2}\|x\|^2$ for all $x \in H$. -/
theorem exists_isProperPotential_not_exists_half_norm_add_sq_le (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ f : H → EReal,
      VariationalAnalysis.IsProperPotential f ∧
        Convex ℝ {q : H × ℝ | f q.1 ≤ q.2} ∧
        LowerSemicontinuous f ∧
        ¬ ∃ x' : H, ∀ x : H,
          ((1 / 2 * ‖x + x'‖ ^ 2 : ℝ) : EReal) ≤ f x + ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  refine ⟨fun _ ↦ (-1 : EReal),
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot (-1 : ℝ), 0, EReal.coe_ne_top (-1 : ℝ)⟩,
    ?_, continuous_const.lowerSemicontinuous, ?_⟩
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    change ((-1 : ℝ) : EReal) ≤ _ at h₁ h₂ ⊢
    rw [EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    nlinarith
  · rintro ⟨x', hx'⟩
    have h0 := hx' 0
    rw [zero_add, norm_zero, sq (0 : ℝ), mul_zero, mul_zero, EReal.coe_zero, add_zero] at h0
    change _ ≤ ((-1 : ℝ) : EReal) at h0
    have hr := EReal.coe_le_coe_iff.mp h0
    linarith [show (0 : ℝ) ≤ 1 / 2 * ‖x'‖ ^ 2 by positivity]

end Witnesses

end MonotoneOperator
