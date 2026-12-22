module

public import PaperLib.Topology.SurfaceMappingClass.BlockSpanSeparation
public import PaperLib.Topology.SurfaceMappingClass.TripleHandedness

/-!
# Uniform Handedness for the Standard Pants Decomposition

This module proves uniform handedness across all `2g - 2` standard pairs of pants on the closed
oriented hyperbolic surface `HyperbolicSurface hg` (`g ≥ 2`) and exports the uniformly
counterclockwise-oriented pants generators:

1. `not_commute_handleCuff_blockNeck` and `not_commute_of_areUltraparallel`: algebraic and
   geometric non-commutation criteria for standard cuffs and block necks.
2. `rawPantsElem`, `IsRawPantsCCW`, and `isRawPantsCCW_iff_zero`: all `2g - 2` standard pants
   have the exact same CCW/CW handedness as handle pants `0`.
3. `pantsGen`, `pantsGen_ne_one`, `pantsGen_isHyperbolic`, `pantsGen_mul_eq_one`, and
   `pantsGen_isCCW`: uniformly CCW-oriented pants boundary generators satisfying
   `pantsGen hg j 2 * pantsGen hg j 1 * pantsGen hg j 0 = 1` and `IsCCWInwardTriple`.
-/

public section

noncomputable section

open Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

/-! ### 2. Algebraic Non-Commutation and Uniform Handedness of Standard Pants -/

section UniformHandedness

/-- For any handle `j₀` outside `[a, b)`, `handleCuff hg j₀` and `blockNeck hg a b hb` do not
commute (witnessed by a representation into `Equiv.Perm (Fin 3)` sending handle `a` to a 3-cycle
and `handleCuff hg j₀` to a transposition). -/
theorem not_commute_handleCuff_blockNeck {g : ℕ} (hg : 2 ≤ g) (j₀ : Fin g) {a b : ℕ}
    (hab : a < b) (hb : b ≤ g) (hout : j₀.val < a ∨ b ≤ j₀.val) :
    ¬ Commute (handleCuff hg j₀) (blockNeck hg a b hb) := by
  intro hc
  have hne_aj : (⟨a, by omega⟩ : Fin g) ≠ j₀ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let dA : Equiv.Perm (Fin 3) := σ₁⁻¹ * σ₂⁻¹ * σ₁ * σ₂
  let dJ : Equiv.Perm (Fin 3) := σ₂⁻¹ * σ₁⁻¹ * σ₂ * σ₁
  let α : Fin g → Equiv.Perm (Fin 3) := fun k ↦
    if k = Fin.rev ⟨a, by omega⟩ then σ₁ else if k = Fin.rev j₀ then σ₂ else 1
  let β : Fin g → Equiv.Perm (Fin 3) := fun k ↦
    if k = Fin.rev ⟨a, by omega⟩ then σ₂ else if k = Fin.rev j₀ then σ₁ else 1
  have hrev_ne : Fin.rev j₀ ≠ Fin.rev ⟨a, by omega⟩ := fun h ↦ hne_aj (Fin.rev_injective h).symm
  have hcomm_at : ∀ k : Fin g,
      (α k)⁻¹ * (β k)⁻¹ * α k * β k =
        if k = Fin.rev ⟨a, by omega⟩ then dA else if k = Fin.rev j₀ then dJ else 1 := fun k ↦ by
    by_cases h1 : k = Fin.rev ⟨a, by omega⟩
    · simp [α, β, h1, dA]
    · by_cases h2 : k = Fin.rev j₀
      · subst h2; simp [α, β, hrev_ne, dJ]
      · simp [α, β, h1, h2]
  have hprod_fin : ∀ (l : List (Fin g)), l.Nodup →
      (l.map fun k ↦ (α k)⁻¹ * (β k)⁻¹ * α k * β k).prod =
        (if Fin.rev ⟨a, by omega⟩ ∈ l then dA else 1) *
        (if Fin.rev j₀ ∈ l then dJ else 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_not, hxs⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons, ih hxs, hcomm_at x]
      have hdAJ : dA * dJ = 1 := by decide
      have hdJA : dJ * dA = 1 := by decide
      by_cases h1 : x = Fin.rev ⟨a, by omega⟩
      · subst h1
        have hj_ne : Fin.rev j₀ ≠ Fin.rev ⟨a, by omega⟩ := hrev_ne
        by_cases hj_xs : Fin.rev j₀ ∈ xs <;>
          simp [hj_ne, hx_not, hj_xs, hdAJ]
      · by_cases h2 : x = Fin.rev j₀
        · subst h2
          by_cases ha_xs : Fin.rev ⟨a, by omega⟩ ∈ xs <;>
            simp [h1, Ne.symm h1, hx_not, ha_xs, hdAJ, hdJA]
        · have h1' : Fin.rev ⟨a, by omega⟩ ≠ x := Ne.symm h1
          have h2' : Fin.rev j₀ ≠ x := Ne.symm h2
          simp [h1, h2, h1', h2']
  have hword : TauCeti.SurfaceGroup.orientableWord α β Fin.elim0 = 1 := by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_eq_map]
    have h1 := hprod_fin (List.finRange g) (List.nodup_finRange g)
    simp only [List.mem_finRange, ↓reduceIte] at h1
    rw [h1]; decide
  let φ : hyperbolicSurfaceGroup hg →* Equiv.Perm (Fin 3) :=
    (TauCeti.SurfaceGroup.Orientable.lift α β Fin.elim0 hword).comp
      (surfaceGroupToOrientable hg)
  have hφ_neck : ∀ r : Fin g, φ (handleNeck hg r) =
      if r = ⟨a, by omega⟩ then dA else if r = j₀ then dJ else 1 := fun r ↦ by
    have h1 : φ (handleNeck hg r) =
        (α (Fin.rev r))⁻¹ * (β (Fin.rev r))⁻¹ * α (Fin.rev r) * β (Fin.rev r) := by
      simp only [φ, MonoidHom.comp_apply, surfaceGroupToOrientable_handleNeck, map_mul, map_inv,
        TauCeti.SurfaceGroup.Orientable.lift_a, TauCeti.SurfaceGroup.Orientable.lift_b]
    rw [h1]
    by_cases h1r : r = ⟨a, by omega⟩
    · subst h1r; simp [α, β, dA]
    · by_cases h2r : r = j₀
      · subst h2r; simp [α, β, h1r, hrev_ne, dJ]
      · have hr1 : Fin.rev r ≠ Fin.rev ⟨a, by omega⟩ := fun h ↦ h1r (Fin.rev_injective h)
        have hr2 : Fin.rev r ≠ Fin.rev j₀ := fun h ↦ h2r (Fin.rev_injective h)
        simp [α, β, h1r, h2r, hr1, hr2]
  have hφ_block : ∀ (b' : ℕ) (_ : a < b') (hb' : b' ≤ b),
      φ (blockNeck hg a b' (hb'.trans hb)) = dA := by
    intro b'
    induction b' with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro hak hkb
      rw [blockNeck_succ hg hak (hkb.trans hb), map_mul, hφ_neck]
      by_cases hka : k = a
      · subst hka
        rw [blockNeck_eq_one_of_le hg le_rfl (by omega), map_one, mul_one, ite_eq_left rfl]
      · have hne1 : (⟨k, by omega⟩ : Fin g) ≠ ⟨a, by omega⟩ := fun h ↦
          hka (congrArg Fin.val h)
        have hne2 : (⟨k, by omega⟩ : Fin g) ≠ j₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne1, ite_eq_right hne2, one_mul, ih (by omega) (by omega)]
  have hφ_cuff : φ (handleCuff hg j₀) = σ₁ := by
    simp only [φ, MonoidHom.comp_apply, surfaceGroupToOrientable_handleCuff,
      TauCeti.SurfaceGroup.Orientable.lift_b, β, hrev_ne, ↓reduceIte]
  have heq := congrArg φ hc.eq
  rw [map_mul, map_mul, hφ_cuff, hφ_block b hab le_rfl] at heq
  have hne_perm : σ₁ * dA ≠ dA * σ₁ := by decide
  exact hne_perm heq

/-- Two hyperbolic surface-group elements with ultraparallel axes cannot commute. -/
theorem not_commute_of_areUltraparallel {g : ℕ} (hg : 2 ≤ g) {x y : hyperbolicSurfaceGroup hg}
    (hx : x ≠ 1) (hy : y ≠ 1)
    (hup : AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx))
      (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy))) :
    ¬ Commute x y := by
  intro hc
  have hc' : Commute (x : PSL(2, ℝ)) (y : PSL(2, ℝ)) := by
    simpa [Commute, SemiconjBy, Subgroup.coe_mul] using congrArg Subtype.val hc.eq
  have hconj := range_geodesicLine_hyperbolicAxis_conj (y : PSL(2, ℝ))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx)
  have hfix : (y : PSL(2, ℝ)) * (x : PSL(2, ℝ)) * (y : PSL(2, ℝ))⁻¹ = (x : PSL(2, ℝ)) := by
    rw [← hc'.eq, mul_inv_cancel_right]
  have hsmul : (y : PSL(2, ℝ)) •
      Set.range (geodesicLine (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx))) =
      Set.range (geodesicLine (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx))) := by
    rw [← hconj]; congr 3
  have hreq := range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy) hsmul
  exact Set.disjoint_left.1 ((areUltraparallel_iff_disjoint _ _).1 hup).1
    (mem_range_self 0) (hreq ▸ mem_range_self 0)

/-- The raw `2g - 2` standard pants triples indexed by `j : Fin (2 * g - 2)` and `k : Fin 3`:
for `j < g`, handle pants `(handleCuff j, handleCuffConj j, (handleNeck j)⁻¹)`;
for `j ≥ g` (`m = j - g`), central pants
`(prefixNeck m, handleNeck (m + 1), (prefixNeck (m + 1))⁻¹)`. -/
def rawPantsElem {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    hyperbolicSurfaceGroup hg :=
  if h : j.val < g then
    match k with
    | ⟨0, _⟩ => handleCuff hg ⟨j.val, h⟩
    | ⟨1, _⟩ => handleCuffConj hg ⟨j.val, h⟩
    | ⟨2, _⟩ => (handleNeck hg ⟨j.val, h⟩)⁻¹
  else
    match k with
    | ⟨0, _⟩ => prefixNeck hg (j.val - g) (by omega)
    | ⟨1, _⟩ => handleNeck hg ⟨j.val - g + 1, by omega⟩
    | ⟨2, _⟩ => (prefixNeck hg (j.val - g + 1) (by omega))⁻¹

/-- Unfolding lemma for `rawPantsElem`. -/
theorem rawPantsElem_def {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawPantsElem hg j k =
      if h : j.val < g then
        match k with
        | ⟨0, _⟩ => handleCuff hg ⟨j.val, h⟩
        | ⟨1, _⟩ => handleCuffConj hg ⟨j.val, h⟩
        | ⟨2, _⟩ => (handleNeck hg ⟨j.val, h⟩)⁻¹
      else
        match k with
        | ⟨0, _⟩ => prefixNeck hg (j.val - g) (by omega)
        | ⟨1, _⟩ => handleNeck hg ⟨j.val - g + 1, by omega⟩
        | ⟨2, _⟩ => (prefixNeck hg (j.val - g + 1) (by omega))⁻¹ := by rfl

/-- Every raw pants boundary element is nontrivial. -/
theorem rawPantsElem_ne_one {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawPantsElem hg j k ≠ 1 := by
  dsimp only [rawPantsElem]
  split_ifs with h
  · fin_cases k
    · exact handleCuff_ne_one hg _
    · exact handleCuffConj_ne_one hg _
    · exact inv_ne_one.2 (handleNeck_ne_one hg _)
  · fin_cases k
    · exact prefixNeck_ne_one hg (m := j.val - g) (by omega)
    · exact handleNeck_ne_one hg _
    · exact inv_ne_one.2 (prefixNeck_ne_one hg (m := j.val - g + 1) (by omega))

/-- Every raw pants triple multiplies to `1` in reverse slot order `g₂ * g₁ * g₀ = 1`. -/
theorem rawPantsElem_mul_eq_one {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    rawPantsElem hg j 2 * rawPantsElem hg j 1 * rawPantsElem hg j 0 = 1 := by
  dsimp only [rawPantsElem]
  split_ifs with h
  · exact handlePants_mul_eq_one hg ⟨j.val, h⟩
  · exact centralPants_mul_eq_one hg (j.val - g) (by omega)

/-- Every raw pants triple is a non-separating pairwise ultraparallel triple. -/
theorem rawPantsElem_areNonSeparatingTriple {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    AreNonSeparatingTriple
      (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0)))
      (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1)))
      (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2))) := by
  have hcast : ∀ {γ₁ γ₂ : hyperbolicSurfaceGroup hg} (h₁ : γ₁ ≠ 1) (h₂ : γ₂ ≠ 1),
      γ₁ = γ₂ →
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg h₁) =
        hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg h₂) := by
    intro _ _ _ _ heq; subst heq; rfl
  by_cases h : j.val < g
  · rw [hcast (rawPantsElem_ne_one hg j 0) (handleCuff_ne_one hg ⟨j.val, h⟩)
          (by simp only [rawPantsElem, h, ↓reduceDIte]),
        hcast (rawPantsElem_ne_one hg j 1) (handleCuffConj_ne_one hg ⟨j.val, h⟩)
          (by simp only [rawPantsElem, h, ↓reduceDIte]),
        hcast (rawPantsElem_ne_one hg j 2) (inv_ne_one.2 (handleNeck_ne_one hg ⟨j.val, h⟩))
          (by simp only [rawPantsElem, h, ↓reduceDIte])]
    exact areNonSeparatingTriple_handlePants hg ⟨j.val, h⟩
  · rw [hcast (rawPantsElem_ne_one hg j 0) (prefixNeck_ne_one hg (m := j.val - g) (by omega))
          (by simp only [rawPantsElem, h, ↓reduceDIte]),
        hcast (rawPantsElem_ne_one hg j 1) (handleNeck_ne_one hg ⟨j.val - g + 1, by omega⟩)
          (by simp only [rawPantsElem, h, ↓reduceDIte]),
        hcast (rawPantsElem_ne_one hg j 2)
          (inv_ne_one.2 (prefixNeck_ne_one hg (m := j.val - g + 1) (by omega)))
          (by simp only [rawPantsElem, h, ↓reduceDIte])]
    exact areNonSeparatingTriple_centralPants hg (m := j.val - g) (by omega)

private theorem areNonSeparatingTriple_reverse {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : AreNonSeparatingTriple g₀ g₁ g₂) : AreNonSeparatingTriple g₂ g₁ g₀ := by
  obtain ⟨h₀, h₁, h₂, hr0, hr1, hr2, hinw⟩ := (areNonSeparatingTriple_def _ _ _).1 h
  obtain ⟨e01, e02, e10, e12, e20, e21⟩ := (areInwardTriple_def _ _ _).1 hinw
  exact (areNonSeparatingTriple_def _ _ _).2
    ⟨h₂, h₁, h₀, hr2, hr1, hr0, (areInwardTriple_def _ _ _).2 ⟨e21, e20, e12, e10, e02, e01⟩⟩

/-- Handedness predicate for raw pants `j`: true iff `(axis r₂ * pslS, axis r₁ * pslS,
axis r₀ * pslS)` is `IsCCWInwardTriple`. -/
def IsRawPantsCCW {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) : Prop :=
  IsCCWInwardTriple
    (hyperbolicAxis
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2)) * pslS)
    (hyperbolicAxis
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1)) * pslS)
    (hyperbolicAxis
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0)) * pslS)

/-- Unfolding lemma for `IsRawPantsCCW`. -/
theorem isRawPantsCCW_def {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    IsRawPantsCCW hg j ↔
      IsCCWInwardTriple
        (hyperbolicAxis
          (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2)) * pslS)
        (hyperbolicAxis
          (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1)) * pslS)
        (hyperbolicAxis
          (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0)) *
            pslS) :=
  Iff.rfl

private theorem affineChordSep_handleCuff_pos {g : ℕ} (hg : 2 ≤ g) (k : Fin g)
    {a b : ℕ} (_hab : a < b) (hb : b ≤ g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hak : a ≤ k.val) (hkb : k.val < b) :
    ∀ p ∈ handleCuffFootprint g k,
      0 < affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
        (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ) := by
  intro p hp
  rw [handleCuffFootprint_def] at hp; obtain ⟨u, rfl⟩ := hp
  rw [diskChord_val, affineChordSep_convex]
  have h1 : 4 * (a : ℝ) ≤ 4 * (k.val : ℝ) := by exact_mod_cast (show 4 * a ≤ 4 * k.val by omega)
  have h2 : 4 * (k.val : ℝ) + 4 ≤ 4 * (b : ℝ) := by
    exact_mod_cast (show 4 * k.val + 4 ≤ 4 * b by omega)
  have h4bN : 4 * (b : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b ≤ 4 * g by omega)
  have hp1 := affineChordSep_diskBoundaryPt_pos (N := 4 * g) (by omega)
    (x₁ := 4 * (a : ℝ) + ε) (y₁ := 4 * (b : ℝ) - ε) (x := 4 * (k.val : ℝ) + 1 / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have hp2 := affineChordSep_diskBoundaryPt_pos (N := 4 * g) (by omega)
    (x₁ := 4 * (a : ℝ) + ε) (y₁ := 4 * (b : ℝ) - ε) (x := 4 * (k.val : ℝ) + 5 / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  by_cases hu0 : (u : ℝ) = 0
  · rw [hu0]; linarith
  · nlinarith [sub_nonneg.2 u.property.2, lt_of_le_of_ne u.property.1 (Ne.symm hu0)]

private theorem affineChordSep_handleCuff_neg {g : ℕ} (hg : 2 ≤ g) (k : Fin g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hside : k.val < a ∨ b ≤ k.val) :
    ∀ p ∈ handleCuffFootprint g k,
      affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
        (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ) < 0 := by
  intro p hp
  rw [handleCuffFootprint_def] at hp; obtain ⟨u, rfl⟩ := hp
  rw [diskChord_val, affineChordSep_convex]
  have h4ab : 4 * (a : ℝ) + 4 ≤ 4 * (b : ℝ) := by exact_mod_cast (show 4 * a + 4 ≤ 4 * b by omega)
  have h4bN : 4 * (b : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b ≤ 4 * g by omega)
  have h4kN : 4 * (k.val : ℝ) + 4 ≤ (4 * g : ℕ) := by
    exact_mod_cast (show 4 * k.val + 4 ≤ 4 * g by omega)
  have hord : (4 * (k.val : ℝ) + 5 / 2 < 4 * (a : ℝ) + ε) ∨
      (4 * (b : ℝ) - ε < 4 * (k.val : ℝ) + 1 / 2) := by
    rcases hside with hlt | hge
    · left
      have : 4 * (k.val : ℝ) + 4 ≤ 4 * (a : ℝ) := by
        exact_mod_cast (show 4 * k.val + 4 ≤ 4 * a by omega)
      linarith
    · right
      have : 4 * (b : ℝ) ≤ 4 * (k.val : ℝ) := by
        exact_mod_cast (show 4 * b ≤ 4 * k.val by omega)
      linarith
  have hn1 := affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
    (x₁ := 4 * (a : ℝ) + ε) (y₁ := 4 * (b : ℝ) - ε) (x := 4 * (k.val : ℝ) + 1 / 2)
    (by positivity) (by linarith) (by linarith) (by positivity) (by linarith)
    (hord.elim (fun h ↦ Or.inr (by linarith)) Or.inl)
  have hn2 := affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
    (x₁ := 4 * (a : ℝ) + ε) (y₁ := 4 * (b : ℝ) - ε) (x := 4 * (k.val : ℝ) + 5 / 2)
    (by positivity) (by linarith) (by linarith) (by positivity) (by linarith)
    (hord.elim Or.inr (fun h ↦ Or.inl (by linarith)))
  by_cases hu0 : (u : ℝ) = 0
  · rw [hu0]; linarith
  · nlinarith [sub_nonneg.2 u.property.2, lt_of_le_of_ne u.property.1 (Ne.symm hu0)]

private theorem affineChordSep_block_pos {g : ℕ} (hg : 2 ≤ g)
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (_hb1 : b₁ ≤ g) (_h2 : a₂ < b₂) (hb2 : b₂ ≤ g)
    {ε₁ ε₂ : ℝ} (_hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1 / 2) (hε₂0 : 0 < ε₂) (_hε₂1 : ε₂ < 1 / 2)
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hε : ε₂ < ε₁) :
    ∀ p ∈ blockFootprint g a₁ b₁ ε₁,
      0 < affineChordSep (2 * π * (4 * (a₂ : ℝ) + ε₂) / (4 * g : ℕ))
        (2 * π * (4 * (b₂ : ℝ) - ε₂) / (4 * g : ℕ)) (p : ℂ) := by
  intro p hp
  have h4a : 4 * (a₂ : ℝ) ≤ 4 * (a₁ : ℝ) := by exact_mod_cast (show 4 * a₂ ≤ 4 * a₁ by omega)
  have h4b : 4 * (b₁ : ℝ) ≤ 4 * (b₂ : ℝ) := by exact_mod_cast (show 4 * b₁ ≤ 4 * b₂ by omega)
  have h4b2N : 4 * (b₂ : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b₂ ≤ 4 * g by omega)
  have hch : ∀ x y : ℝ, 4 * (a₂ : ℝ) + ε₂ < x → x < y → y < 4 * (b₂ : ℝ) - ε₂ →
      ∀ w : unitInterval, 0 < affineChordSep (2 * π * (4 * (a₂ : ℝ) + ε₂) / (4 * g : ℕ))
        (2 * π * (4 * (b₂ : ℝ) - ε₂) / (4 * g : ℕ)) (diskChord (4 * g) x y w : ℂ) := by
    intro x y hx hxy hy w
    rw [diskChord_val, affineChordSep_convex]
    have hp1 := affineChordSep_diskBoundaryPt_pos (N := 4 * g) (by omega)
      (x₁ := 4 * (a₂ : ℝ) + ε₂) (y₁ := 4 * (b₂ : ℝ) - ε₂) (x := x)
      (by positivity) (by linarith) hx (by linarith)
    have hp2 := affineChordSep_diskBoundaryPt_pos (N := 4 * g) (by omega)
      (x₁ := 4 * (a₂ : ℝ) + ε₂) (y₁ := 4 * (b₂ : ℝ) - ε₂) (x := y)
      (by positivity) (by linarith) (by linarith) hy
    by_cases hw0 : (w : ℝ) = 0
    · rw [hw0]; linarith
    · nlinarith [sub_nonneg.2 w.property.2, lt_of_le_of_ne w.property.1 (Ne.symm hw0)]
  rw [mem_blockFootprint_iff_chord] at hp
  rcases hp with ⟨w, rfl⟩ | ⟨v, hv1, hv2, ⟨w, rfl⟩⟩
  · have : 4 * (a₁ : ℝ) + 4 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast (show 4 * a₁ + 4 ≤ 4 * b₁ by omega)
    exact hch _ _ (by linarith) (by linarith) (by linarith) w
  · have hv_l : 4 * (a₁ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_r : (v : ℝ) + 1 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast hv2
    exact hch _ _ (by linarith) (by linarith) (by linarith) w

private theorem affineChordSep_block_neg {g : ℕ} (hg : 2 ≤ g)
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (hb1 : b₁ ≤ g) (h2 : a₂ < b₂) (hb2 : b₂ ≤ g)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1 / 2) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1 / 2)
    (hside : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    ∀ p ∈ blockFootprint g a₁ b₁ ε₁,
      affineChordSep (2 * π * (4 * (a₂ : ℝ) + ε₂) / (4 * g : ℕ))
        (2 * π * (4 * (b₂ : ℝ) - ε₂) / (4 * g : ℕ)) (p : ℂ) < 0 := by
  intro p hp
  have h4a2b2 : 4 * (a₂ : ℝ) + 4 ≤ 4 * (b₂ : ℝ) := by
    exact_mod_cast (show 4 * a₂ + 4 ≤ 4 * b₂ by omega)
  have h4b2N : 4 * (b₂ : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b₂ ≤ 4 * g by omega)
  have h4b1N : 4 * (b₁ : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b₁ ≤ 4 * g by omega)
  have hch : ∀ x y : ℝ, 0 ≤ x → x < y → y < (4 * g : ℕ) →
      (y < 4 * (a₂ : ℝ) + ε₂ ∨ 4 * (b₂ : ℝ) - ε₂ < x) →
      ∀ w : unitInterval, affineChordSep (2 * π * (4 * (a₂ : ℝ) + ε₂) / (4 * g : ℕ))
        (2 * π * (4 * (b₂ : ℝ) - ε₂) / (4 * g : ℕ)) (diskChord (4 * g) x y w : ℂ) < 0 := by
    intro x y hx0 hxy hyN hord w
    rw [diskChord_val, affineChordSep_convex]
    have hn1 := affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
      (x₁ := 4 * (a₂ : ℝ) + ε₂) (y₁ := 4 * (b₂ : ℝ) - ε₂) (x := x)
      (by positivity) (by linarith) (by linarith) hx0 (by linarith)
      (hord.elim (fun h ↦ Or.inr (by linarith)) Or.inl)
    have hn2 := affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
      (x₁ := 4 * (a₂ : ℝ) + ε₂) (y₁ := 4 * (b₂ : ℝ) - ε₂) (x := y)
      (by positivity) (by linarith) (by linarith) (by linarith) hyN
      (hord.elim Or.inr (fun h ↦ Or.inl (by linarith)))
    by_cases hw0 : (w : ℝ) = 0
    · rw [hw0]; linarith
    · nlinarith [sub_nonneg.2 w.property.2, lt_of_le_of_ne w.property.1 (Ne.symm hw0)]
  have hside' : 4 * (b₁ : ℝ) ≤ 4 * (a₂ : ℝ) ∨ 4 * (b₂ : ℝ) ≤ 4 * (a₁ : ℝ) := by
    rcases hside with h | h
    · left; exact_mod_cast (show 4 * b₁ ≤ 4 * a₂ by omega)
    · right; exact_mod_cast (show 4 * b₂ ≤ 4 * a₁ by omega)
  rw [mem_blockFootprint_iff_chord] at hp
  rcases hp with ⟨w, rfl⟩ | ⟨v, hv1, hv2, ⟨w, rfl⟩⟩
  · have : 4 * (a₁ : ℝ) + 4 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast (show 4 * a₁ + 4 ≤ 4 * b₁ by omega)
    exact hch _ _ (by positivity) (by linarith) (by linarith)
      (hside'.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))) w
  · have hv_l : 4 * (a₁ : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_r : (v : ℝ) + 1 ≤ 4 * (b₁ : ℝ) := by exact_mod_cast hv2
    exact hch _ _ (by linarith) (by linarith) (by linarith)
      (hside'.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))) w

private theorem handleCuffCurve_orb {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    ∀ w ∈ Set.range (handleCuffCurve hg j),
      ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
        x ∈ handleCuffFootprint g j ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨n, x, hx, hpt⟩ := handleCuffCurve_mem_zpow_footprint hg j t
  exact ⟨handleCuff hg j ^ n, x, hx, by simpa only [Subgroup.coe_zpow] using hpt⟩

private theorem blockSpanCurve_orb {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ w ∈ Set.range (blockSpanCurve hg a b hab hb ε hε0 hε1),
      ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
        x ∈ blockFootprint g a b ε ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x := by
  rintro _ ⟨t, rfl⟩
  exact blockSpanCurve_mem_orbit_footprint hg a b hab hb hε0 hε1 t

private theorem isRawPantsCCW_iff_of_blockEdge {g : ℕ} (hg : 2 ≤ g)
    (j₁ j₂ : Fin (2 * g - 2)) {a b : ℕ} (hab : a < b) (hb : b ≤ g)
    (hneck_ne : blockNeck hg a b hb ≠ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (k₁ k₂ : Fin 3)
    (hraw1 : rawPantsElem hg j₁ 2 = (blockNeck hg a b hb)⁻¹)
    (hraw2_c : rawPantsElem hg j₂ 0 = blockNeck hg a b hb ∨
               rawPantsElem hg j₂ 1 = blockNeck hg a b hb ∨
               rawPantsElem hg j₂ 2 = blockNeck hg a b hb)
    (hnc01 : ¬ Commute (blockNeck hg a b hb) (rawPantsElem hg j₁ k₁))
    (hnc02 : ¬ Commute (blockNeck hg a b hb) (rawPantsElem hg j₂ k₂))
    (hnc12 : ¬ Commute (rawPantsElem hg j₁ k₁) (rawPantsElem hg j₂ k₂))
    {c₁ c₂ : ℝ → ℍ} (hc₁ : Continuous c₁)
    (hc₁_eq : ∀ t, c₁ (t + 1) = (rawPantsElem hg j₁ k₁ : PSL(2, ℝ)) • c₁ t)
    (hc₂ : Continuous c₂)
    (hc₂_eq : ∀ t, c₂ (t + 1) = (rawPantsElem hg j₂ k₂ : PSL(2, ℝ)) • c₂ t)
    {F₁ F₂ : Set (closedBall (0 : ℂ) 1)}
    (hF₁_nv : ∀ p ∈ F₁, ∀ k : Fin (4 * g), p ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k 0)
    (hF₁_pair : ∀ p ∈ F₁, diskBoundaryPair g p ∈ F₁)
    (hF₂_nv : ∀ p ∈ F₂, ∀ k : Fin (4 * g), p ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k 0)
    (hF₂_pair : ∀ p ∈ F₂, diskBoundaryPair g p ∈ F₂)
    (hc₁_orb : ∀ w ∈ Set.range c₁, ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ F₁ ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x)
    (hc₂_orb : ∀ w ∈ Set.range c₂, ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ F₂ ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x)
    (hF₁_pos : ∀ p ∈ F₁, 0 < affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
      (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ))
    (hF₂_neg : ∀ p ∈ F₂, affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
      (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ) < 0)
    (hF₁_disj : Disjoint (blockFootprint g a b ε) F₁)
    (hF₂_disj : Disjoint (blockFootprint g a b ε) F₂)
    {t₁ t₂ u₁ u₂ : ℝ} (hu₁_pos : 4 * (a : ℝ) + ε < u₁) (hu₁_lt : u₁ < 4 * (b : ℝ) - ε)
    (hu₁_corn : ∀ v : ℕ, 4 * a < v → v < 4 * b → u₁ < (v : ℝ) - ε ∨ (v : ℝ) + ε < u₁)
    (hq₁_mem : diskBoundaryPt (4 * g) u₁ ∈ F₁)
    (hc₁_t₁ : c₁ t₁ = diskToH hg (diskBoundaryPt (4 * g) u₁))
    (hu₂0 : 0 ≤ u₂) (hu₂N : u₂ < (4 * g : ℕ))
    (hu₂_out : u₂ < 4 * (a : ℝ) + ε ∨ 4 * (b : ℝ) - ε < u₂)
    (hq₂_mem : diskBoundaryPt (4 * g) u₂ ∈ F₂)
    (hc₂_t₂ : c₂ t₂ = diskToH hg (diskBoundaryPt (4 * g) u₂))
    (hk₁_ne : k₁ ≠ 2)
    (hk₂_ne : (rawPantsElem hg j₂ 0 = blockNeck hg a b hb → k₂ ≠ 0) ∧
              (rawPantsElem hg j₂ 1 = blockNeck hg a b hb → k₂ ≠ 1) ∧
              (rawPantsElem hg j₂ 2 = blockNeck hg a b hb → k₂ ≠ 2)) :
    IsRawPantsCCW hg j₁ ↔ IsRawPantsCCW hg j₂ := by
  have hsep := blockSpan_separates_block_and_outside hg hab hb hneck_ne hε0 hε1
    (rawPantsElem_ne_one hg j₁ k₁) (rawPantsElem_ne_one hg j₂ k₂) hnc01 hnc02 hnc12
    hc₁ hc₁_eq hc₂ hc₂_eq hF₁_nv hF₁_pair hF₂_nv hF₂_pair hc₁_orb hc₂_orb
    hF₁_pos hF₂_neg hF₁_disj hF₂_disj hu₁_pos hu₁_lt hu₁_corn hq₁_mem hc₁_t₁
    hu₂0 hu₂N hu₂_out hq₂_mem hc₂_t₂
  have hdic1 := isCCWInwardTriple_mul_pslS_dichotomy
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₁ 2))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₁ 1))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₁ 0))
    (by simpa [Subgroup.coe_mul] using congrArg Subtype.val (rawPantsElem_mul_eq_one hg j₁))
    (areNonSeparatingTriple_reverse (rawPantsElem_areNonSeparatingTriple hg j₁))
  have hdic2 := isCCWInwardTriple_mul_pslS_dichotomy
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₂ 2))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₂ 1))
    (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j₂ 0))
    (by simpa [Subgroup.coe_mul] using congrArg Subtype.val (rawPantsElem_mul_eq_one hg j₂))
    (areNonSeparatingTriple_reverse (rawPantsElem_areNonSeparatingTriple hg j₂))
  have hax_eq : ∀ {x y : hyperbolicSurfaceGroup hg} (hx : x ≠ 1) (hy : y ≠ 1), x = y →
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx) =
        hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy) := by
    intro _ _ _ _ e; subst e; rfl
  have hax_inv : ∀ {x y : hyperbolicSurfaceGroup hg} (hx : x ≠ 1) (hy : y ≠ 1), x = y⁻¹ →
      boundaryLeftHalfPlane
        (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx) * pslS) =
      boundaryLeftHalfPlane
        (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy)) := by
    intro x y hx hy heq; subst heq
    exact boundaryLeftHalfPlane_hyperbolicAxis_inv_mul_pslS
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy)
  have ha1 : IsRawPantsCCW hg j₁ ↔
      attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (rawPantsElem_ne_one hg j₁ k₁)) ∈
        boundaryLeftHalfPlane
          (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne)) := by
    rw [isRawPantsCCW_def, ← hax_inv (rawPantsElem_ne_one hg j₁ 2) hneck_ne hraw1]
    fin_cases k₁
    · exact hdic1.2.2.1
    · exact hdic1.2.1
    · exact absurd rfl hk₁_ne
  have ha2 : IsRawPantsCCW hg j₂ ↔
      attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (rawPantsElem_ne_one hg j₂ k₂)) ∈
        boundaryLeftHalfPlane
          (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne) * pslS) := by
    rw [isRawPantsCCW_def]
    rcases hraw2_c with h0 | h1 | h2
    · rw [← hax_eq (rawPantsElem_ne_one hg j₂ 0) hneck_ne h0]
      fin_cases k₂
      · exact absurd rfl (hk₂_ne.1 h0)
      · exact hdic2.2.2.2.2.2.2
      · exact hdic2.2.2.2.2.2.1
    · rw [← hax_eq (rawPantsElem_ne_one hg j₂ 1) hneck_ne h1]
      fin_cases k₂
      · exact hdic2.2.2.2.2.1
      · exact absurd rfl (hk₂_ne.2.1 h1)
      · exact hdic2.2.2.2.1
    · rw [← hax_eq (rawPantsElem_ne_one hg j₂ 2) hneck_ne h2]
      fin_cases k₂
      · exact hdic2.2.2.1
      · exact hdic2.2.1
      · exact absurd rfl (hk₂_ne.2.2 h2)
  have hfp02 := disjoint_fixedPoints_of_not_commute_surfaceGroup hg hneck_ne
    (rawPantsElem_ne_one hg j₂ k₂) hnc02
  have hne0 : attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (rawPantsElem_ne_one hg j₂ k₂)) ≠
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne) •
        ((0 : ℝ) : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_zero]
    exact fun h ↦ Set.disjoint_left.1 hfp02 (mem_insert _ _)
      (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have hneinf : attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg
        (rawPantsElem_ne_one hg j₂ k₂)) ≠
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne) •
        (∞ : OnePoint ℝ) := by
    rw [hyperbolicAxis_smul_infty]
    exact fun h ↦ Set.disjoint_left.1 hfp02 (mem_insert_of_mem _ (mem_singleton _))
      (h ▸ mem_insert_of_mem _ (mem_singleton _))
  rw [ha1, ha2, mem_boundaryLeftHalfPlane_mul_pslS_iff hne0 hneinf]
  exact hsep

/-- Distinct handle necks `handleNeck hg ⟨m + 1, _⟩` and `handleNeck hg ⟨m + 2, _⟩` do not
commute when `m + 3 < g` (witnessed by a 3-handle representation into `Equiv.Perm (Fin 5)`). -/
private theorem not_commute_handleNeck_succ {g : ℕ} (hg : 2 ≤ g) {m : ℕ} (hm : m + 3 < g) :
    ¬ Commute (handleNeck hg ⟨m + 1, by omega⟩) (handleNeck hg ⟨m + 2, by omega⟩) := by
  let pA0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let pB0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
  let pA1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
  let pB1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4
  let pA2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
  let pB2 : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 2 4
  let c0 := pA0⁻¹ * pB0⁻¹ * pA0 * pB0
  let c1 := pA1⁻¹ * pB1⁻¹ * pA1 * pB1
  let c2 := pA2⁻¹ * pB2⁻¹ * pA2 * pB2
  let i0 : Fin g := Fin.rev ⟨0, by omega⟩
  let i1 : Fin g := Fin.rev ⟨m + 1, by omega⟩
  let i2 : Fin g := Fin.rev ⟨m + 2, by omega⟩
  have h21 : i2 < i1 := by change g - (m + 2 + 1) < g - (m + 1 + 1); omega
  have h10 : i1 < i0 := by change g - (m + 1 + 1) < g - (0 + 1); omega
  have h20 : i2 < i0 := lt_trans h21 h10
  let α : Fin g → Equiv.Perm (Fin 5) := fun i ↦
    if i = i2 then pA2 else if i = i1 then pA1 else if i = i0 then pA0 else 1
  let β : Fin g → Equiv.Perm (Fin 5) := fun i ↦
    if i = i2 then pB2 else if i = i1 then pB1 else if i = i0 then pB0 else 1
  have hterm : ∀ i : Fin g, (α i)⁻¹ * (β i)⁻¹ * α i * β i =
      if i = i2 then c2 else if i = i1 then c1 else if i = i0 then c0 else 1 := fun i ↦ by
    by_cases h2 : i = i2; · subst h2; simp [α, β, c2]
    · by_cases h1 : i = i1; · subst h1; simp [α, β, h2, c1]
      · by_cases h0 : i = i0; · subst h0; simp [α, β, h2, h1, c0]
        · simp [α, β, h2, h1, h0]
  have hprod_ord : ∀ (l : List (Fin g)), l.Pairwise (· < ·) →
      (l.map fun i ↦ (α i)⁻¹ * (β i)⁻¹ * α i * β i).prod =
        (if i2 ∈ l then c2 else 1) * (if i1 ∈ l then c1 else 1) * (if i0 ∈ l then c0 else 1) := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.1 hl
      rw [List.map_cons, List.prod_cons, ih hxs, hterm x]
      by_cases h2 : x = i2
      · subst h2; have hnot2 : i2 ∉ xs := fun h ↦ (lt_irrefl i2) (hx_lt i2 h)
        by_cases h1m : i1 ∈ xs <;> by_cases h0m : i0 ∈ xs <;>
          simp [hnot2, h1m, h0m, ne_of_gt h21, ne_of_gt h20, mul_assoc]
      · by_cases h1 : x = i1
        · subst h1; have hnot2 : i2 ∉ xs := fun h ↦ not_lt.2 h21.le (hx_lt i2 h)
          have hnot1 : i1 ∉ xs := fun h ↦ (lt_irrefl i1) (hx_lt i1 h)
          by_cases h0m : i0 ∈ xs <;> simp [h2, hnot2, hnot1, h0m, ne_of_gt h10, ne_of_lt h21]
        · by_cases h0 : x = i0
          · subst h0; have hnot2 : i2 ∉ xs := fun h ↦ not_lt.2 h20.le (hx_lt i2 h)
            have hnot1 : i1 ∉ xs := fun h ↦ not_lt.2 h10.le (hx_lt i1 h)
            have hnot0 : i0 ∉ xs := fun h ↦ (lt_irrefl i0) (hx_lt i0 h)
            simp [h2, h1, hnot2, hnot1, hnot0, ne_of_lt h20, ne_of_lt h10]
          · simp [h2, h1, h0, Ne.symm h2, Ne.symm h1, Ne.symm h0]
  have hpw : (List.finRange g).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simpa [List.getElem_finRange] using hab
  have hword : TauCeti.SurfaceGroup.orientableWord α β Fin.elim0 = 1 := by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_eq_map, hprod_ord _ hpw]
    simp only [List.mem_finRange, ↓reduceIte]; decide
  let φ : hyperbolicSurfaceGroup hg →* Equiv.Perm (Fin 5) :=
    (TauCeti.SurfaceGroup.Orientable.lift α β Fin.elim0 hword).comp (surfaceGroupToOrientable hg)
  have hφ : ∀ k : Fin g, φ (handleNeck hg k) =
      (α (Fin.rev k))⁻¹ * (β (Fin.rev k))⁻¹ * α (Fin.rev k) * β (Fin.rev k) := fun k ↦ by
    simp only [φ, MonoidHom.comp_apply, surfaceGroupToOrientable_handleNeck, map_mul, map_inv,
      TauCeti.SurfaceGroup.Orientable.lift_a, TauCeti.SurfaceGroup.Orientable.lift_b]
  intro hc; have h := congrArg φ hc.eq
  rw [map_mul, map_mul, hφ, hφ] at h
  change ((α i1)⁻¹ * (β i1)⁻¹ * α i1 * β i1) * ((α i2)⁻¹ * (β i2)⁻¹ * α i2 * β i2) =
    ((α i2)⁻¹ * (β i2)⁻¹ * α i2 * β i2) * ((α i1)⁻¹ * (β i1)⁻¹ * α i1 * β i1) at h
  rw [hterm, hterm, ite_eq_right (ne_of_gt h21), ite_eq_left rfl, ite_eq_left rfl] at h
  exact (show c1 * c2 ≠ c2 * c1 by decide) h

private theorem handleCuff_zero_mem (g : ℕ) (k : Fin g) :
    diskBoundaryPt (4 * g) (4 * (k.val : ℝ) + 1 / 2) ∈ handleCuffFootprint g k := by
  rw [handleCuffFootprint_def]
  exact ⟨⟨0, le_rfl, zero_le_one⟩, diskChord_zero _ _ _⟩

private theorem block_zero_mem (g a b : ℕ) (ε : ℝ) :
    diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε) ∈ blockFootprint g a b ε := by
  rw [mem_blockFootprint_iff_chord]
  exact Or.inl ⟨⟨0, le_rfl, zero_le_one⟩, diskChord_zero _ _ _⟩

private theorem not_commute_handleNeck_handleCuff {g : ℕ} (hg : 2 ≤ g) (k : Fin g) :
    ¬ Commute (handleNeck hg k) (handleCuff hg k) := fun hc ↦
  (not_commute_triple_of_mul_eq_one (handlePants_mul_eq_one hg k)
    (not_commute_handleCuff_handleCuffConj hg k)).2.2 hc.inv_left

/-- **Uniform handedness across all `2g - 2` standard pants**: every standard pair of pants has
the exact same CCW/CW handedness as handle pants `0`. -/
theorem isRawPantsCCW_iff_zero {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    IsRawPantsCCW hg j ↔ IsRawPantsCCW hg ⟨0, by omega⟩ := by
  by_cases hg2 : g = 2
  · rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]
    · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]; symm
      have hneck01 : handleNeck hg ⟨1, by omega⟩ = (handleNeck hg ⟨0, by omega⟩)⁻¹ := by
        have hlast := handleNeck_last_eq_inv_prefixNeck hg
        rw [show (⟨g - 1, by omega⟩ : Fin g) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega),
          show prefixNeck hg (g - 2) (by omega) = prefixNeck hg 0 (by omega) from by
            congr 1; omega, prefixNeck_zero] at hlast
        exact hlast
      have h0_eq : blockNeck hg 0 1 (by omega) = handleNeck hg ⟨0, by omega⟩ :=
        blockNeck_single hg ⟨0, by omega⟩
      have hr0_0 : rawPantsElem hg ⟨0, by omega⟩ 0 = handleCuff hg ⟨0, by omega⟩ := by
        simp only [rawPantsElem, show 0 < g by omega, ↓reduceDIte]
      have hr0_2 : rawPantsElem hg ⟨0, by omega⟩ 2 = (blockNeck hg 0 1 (by omega))⁻¹ := by
        simp only [rawPantsElem, show 0 < g by omega, ↓reduceDIte, h0_eq]
      have hr1_0 : rawPantsElem hg ⟨1, by omega⟩ 0 = handleCuff hg ⟨1, by omega⟩ := by
        simp only [rawPantsElem, show 1 < g by omega, ↓reduceDIte]
      have hr1_2 : rawPantsElem hg ⟨1, by omega⟩ 2 = blockNeck hg 0 1 (by omega) := by
        simp only [rawPantsElem, show 1 < g by omega, ↓reduceDIte, h0_eq, hneck01, inv_inv]
      have hnc01 : ¬ Commute (blockNeck hg 0 1 (by omega)) (rawPantsElem hg ⟨0, by omega⟩ 0) := by
        rw [h0_eq, hr0_0]; exact not_commute_handleNeck_handleCuff hg ⟨0, by omega⟩
      have hnc02 : ¬ Commute (blockNeck hg 0 1 (by omega)) (rawPantsElem hg ⟨1, by omega⟩ 0) := by
        rw [hr1_0]
        exact fun hc ↦ not_commute_handleCuff_blockNeck hg ⟨1, by omega⟩ (by omega) (by omega)
          (Or.inr (show 1 ≤ (⟨1, by omega⟩ : Fin g).val by dsimp; omega)) hc.symm
      have hnc12 : ¬ Commute (rawPantsElem hg ⟨0, by omega⟩ 0)
          (rawPantsElem hg ⟨1, by omega⟩ 0) := by
        rw [hr0_0, hr1_0]
        exact not_commute_handleCuff_handleCuff hg
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      refine isRawPantsCCW_iff_of_blockEdge hg ⟨0, by omega⟩ ⟨1, by omega⟩ (by omega) (by omega)
        (h0_eq ▸ handleNeck_ne_one hg ⟨0, by omega⟩) (ε := 1 / 4) (by norm_num) (by norm_num) 0 0
        hr0_2 (Or.inr (Or.inr hr1_2)) hnc01 hnc02 hnc12
        (continuous_handleCuffCurve hg ⟨0, by omega⟩)
        (fun t ↦ by rw [hr0_0]; exact handleCuffCurve_add_one hg ⟨0, by omega⟩ t)
        (continuous_handleCuffCurve hg ⟨1, by omega⟩)
        (fun t ↦ by rw [hr1_0]; exact handleCuffCurve_add_one hg ⟨1, by omega⟩ t)
        (handleCuffFootprint_nonVertex hg _) (handleCuffFootprint_pair_mem hg _)
        (handleCuffFootprint_nonVertex hg _) (handleCuffFootprint_pair_mem hg _)
        (handleCuffCurve_orb hg _) (handleCuffCurve_orb hg _)
        (affineChordSep_handleCuff_pos hg ⟨0, by omega⟩ (by omega) (by omega) (by norm_num)
          (by norm_num) le_rfl (by dsimp; omega))
        (affineChordSep_handleCuff_neg hg ⟨1, by omega⟩ (by omega) (by omega) (by norm_num)
          (by norm_num) (Or.inr le_rfl))
        (disjoint_handleCuffFootprint_blockFootprint hg ⟨0, by omega⟩ (by omega) (by omega)
          (by norm_num) (by norm_num)).symm
        (disjoint_handleCuffFootprint_blockFootprint hg ⟨1, by omega⟩ (by omega) (by omega)
          (by norm_num) (by norm_num)).symm
        (t₁ := 0) (t₂ := 0) (u₁ := 1 / 2) (u₂ := 9 / 2) (by norm_num) (by norm_num)
        (fun v hv1 _ ↦ Or.inl (by have : (1 : ℝ) ≤ (v : ℝ) := (by exact_mod_cast hv1); linarith))
        (by simpa using handleCuff_zero_mem g ⟨0, by omega⟩)
        (by rw [handleCuffCurve_zero]; norm_num) (by norm_num)
        (by have : (8 : ℝ) = (4 * g : ℕ) := (by exact_mod_cast (show 8 = 4 * g by omega)); linarith)
        (Or.inr (by norm_num))
        (by convert handleCuff_zero_mem g ⟨1, by omega⟩ using 2; norm_num)
        (by rw [handleCuffCurve_zero]; norm_num) (by decide)
        ⟨fun h ↦ absurd (by rw [h]) hnc02,
         fun h ↦ by
           exfalso; simp only [rawPantsElem, show 1 < g by omega, ↓reduceDIte, h0_eq] at h
           have h1' : (handleNeck hg ⟨1, by omega⟩)⁻¹ = handleNeck hg ⟨0, by omega⟩ := by
             rw [hneck01, inv_inv]
           exact (not_commute_triple_of_mul_eq_one (handlePants_mul_eq_one hg ⟨1, by omega⟩)
             (not_commute_handleCuff_handleCuffConj hg ⟨1, by omega⟩)).2.1
             (by rw [h1', h]; exact Commute.refl _),
         fun _ ↦ by decide⟩
  · have hg3 : 3 ≤ g := by omega
    -- Step A: handle 0 ↔ central 0 (across `handleNeck 0 = prefixNeck 0`).
    have h0_c0 : IsRawPantsCCW hg ⟨0, by omega⟩ ↔ IsRawPantsCCW hg ⟨g, by omega⟩ := by
      have h0_eq : blockNeck hg 0 1 (by omega) = handleNeck hg ⟨0, by omega⟩ :=
        blockNeck_single hg ⟨0, by omega⟩
      have hr0_0 : rawPantsElem hg ⟨0, by omega⟩ 0 = handleCuff hg ⟨0, by omega⟩ := by
        simp only [rawPantsElem, show 0 < g by omega, ↓reduceDIte]
      have hr0_2 : rawPantsElem hg ⟨0, by omega⟩ 2 = (blockNeck hg 0 1 (by omega))⁻¹ := by
        simp only [rawPantsElem, show 0 < g by omega, ↓reduceDIte, h0_eq]
      have hraw2_0 : rawPantsElem hg ⟨g, by omega⟩ 0 = blockNeck hg 0 1 (by omega) := by
        simp only [rawPantsElem, lt_irrefl, ↓reduceDIte, Nat.sub_self, prefixNeck_zero, h0_eq]
      have hraw2_1 : rawPantsElem hg ⟨g, by omega⟩ 1 = handleNeck hg ⟨1, by omega⟩ := by
        simp only [rawPantsElem, lt_irrefl, ↓reduceDIte, Nat.sub_self, zero_add]
      have hnc01 : ¬ Commute (blockNeck hg 0 1 (by omega)) (rawPantsElem hg ⟨0, by omega⟩ 0) := by
        rw [h0_eq, hr0_0]; exact not_commute_handleNeck_handleCuff hg ⟨0, by omega⟩
      have hnc02 : ¬ Commute (blockNeck hg 0 1 (by omega)) (rawPantsElem hg ⟨g, by omega⟩ 1) := by
        rw [hraw2_1, h0_eq, ← prefixNeck_zero hg]
        exact not_commute_prefixNeck_handleNeck hg (m := 0) (by omega)
      have hnc12 : ¬ Commute (rawPantsElem hg ⟨0, by omega⟩ 0)
          (rawPantsElem hg ⟨g, by omega⟩ 1) := by
        rw [hraw2_1, hr0_0, ← blockNeck_single hg ⟨1, by omega⟩]
        exact not_commute_handleCuff_blockNeck hg ⟨0, by omega⟩ (by omega) (by omega)
          (Or.inl (by dsimp; omega))
      refine isRawPantsCCW_iff_of_blockEdge hg ⟨0, by omega⟩ ⟨g, by omega⟩ (by omega) (by omega)
        (h0_eq ▸ handleNeck_ne_one hg ⟨0, by omega⟩) (ε := 1 / 4) (by norm_num) (by norm_num) 0 1
        hr0_2 (Or.inl hraw2_0) hnc01 hnc02 hnc12
        (continuous_handleCuffCurve hg ⟨0, by omega⟩)
        (fun t ↦ by rw [hr0_0]; exact handleCuffCurve_add_one hg ⟨0, by omega⟩ t)
        (continuous_blockSpanCurve hg 1 2 (by omega) (by omega) (1 / 4) (by norm_num) (by norm_num))
        (fun t ↦ by
          rw [hraw2_1, ← blockNeck_single hg ⟨1, by omega⟩]
          exact blockSpanCurve_add_one hg 1 2 (by omega) (by omega) (1 / 4) (by norm_num)
            (by norm_num) t)
        (handleCuffFootprint_nonVertex hg _) (handleCuffFootprint_pair_mem hg _)
        (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
        (handleCuffCurve_orb hg _)
        (blockSpanCurve_orb hg 1 2 (by omega) (by omega) (by norm_num) (by norm_num))
        (affineChordSep_handleCuff_pos hg ⟨0, by omega⟩ (by omega) (by omega) (by norm_num)
          (by norm_num) le_rfl (by dsimp; omega))
        (affineChordSep_block_neg hg (by omega) (by omega) (by omega) (by omega) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (Or.inr le_rfl))
        (disjoint_handleCuffFootprint_blockFootprint hg ⟨0, by omega⟩ (by omega) (by omega)
          (by norm_num) (by norm_num)).symm
        (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl))
        (t₁ := 0) (t₂ := 0) (u₁ := 1 / 2) (u₂ := 4 + 1 / 4) (by norm_num) (by norm_num)
        (fun v hv1 _ ↦ Or.inl (by have : (1 : ℝ) ≤ (v : ℝ) := (by exact_mod_cast hv1); linarith))
        (by simpa using handleCuff_zero_mem g ⟨0, by omega⟩)
        (by rw [handleCuffCurve_zero]; norm_num) (by norm_num)
        (by have : (12 : ℝ) ≤ (4 * g : ℕ) := (by exact_mod_cast (show 12 ≤ 4 * g by omega))
            linarith)
        (Or.inr (by norm_num))
        (by simpa using block_zero_mem g 1 2 (1 / 4))
        (by rw [blockSpanCurve_zero]; norm_num) (by decide)
        ⟨fun _ ↦ by decide, fun h ↦ absurd (by rw [h]) hnc02,
         fun h ↦ by
           exfalso
           have h3 := (not_commute_triple_of_mul_eq_one (centralPants_mul_eq_one hg 0 (by omega))
             (not_commute_prefixNeck_handleNeck hg (m := 0) (by omega))).2.2
           have hraw2_2 : rawPantsElem hg ⟨g, by omega⟩ 2 = (prefixNeck hg 1 (by omega))⁻¹ := by
             simp only [rawPantsElem, lt_irrefl, ↓reduceDIte, Nat.sub_self, zero_add]
           rw [hraw2_2, h0_eq, ← prefixNeck_zero hg] at h
           exact h3 (by rw [h]; exact Commute.refl _)⟩
    -- Step B: central `m` ↔ central `m + 1` (across `prefixNeck (m + 1)`).
    have hcm_succ : ∀ m : ℕ, (hm : m + 3 < g) →
        IsRawPantsCCW hg ⟨g + m, by omega⟩ ↔ IsRawPantsCCW hg ⟨g + (m + 1), by omega⟩ := by
      intro m hm
      have hpre_eq : blockNeck hg 0 (m + 2) (by omega) = prefixNeck hg (m + 1) (by omega) :=
        blockNeck_zero_eq_prefixNeck hg (m + 1) (by omega)
      have hr1_1 : rawPantsElem hg ⟨g + m, by omega⟩ 1 = handleNeck hg ⟨m + 1, by omega⟩ := by
        simp only [rawPantsElem, show ¬ g + m < g by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hr1_2 : rawPantsElem hg ⟨g + m, by omega⟩ 2 = (blockNeck hg 0 (m + 2) (by omega))⁻¹ := by
        simp only [rawPantsElem, show ¬ g + m < g by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
          hpre_eq]
      have hr2_0 : rawPantsElem hg ⟨g + (m + 1), by omega⟩ 0 =
          blockNeck hg 0 (m + 2) (by omega) := by
        simp only [rawPantsElem, show ¬ g + (m + 1) < g by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, hpre_eq]
      have hr2_1 : rawPantsElem hg ⟨g + (m + 1), by omega⟩ 1 = handleNeck hg ⟨m + 2, by omega⟩ := by
        simp only [rawPantsElem, show ¬ g + (m + 1) < g by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
      have hr_pos : 0 < prefixRadius (m + 1) := prefixRadius_pos (m + 1)
      have hr_lt : prefixRadius (m + 1) < 1 / 4 := prefixRadius_lt_quarter (m + 1)
      have hnc01 : ¬ Commute (blockNeck hg 0 (m + 2) (by omega))
          (rawPantsElem hg ⟨g + m, by omega⟩ 1) := by
        rw [hpre_eq, hr1_1]
        exact fun hc ↦ (not_commute_triple_of_mul_eq_one (centralPants_mul_eq_one hg m (by omega))
          (not_commute_prefixNeck_handleNeck hg (m := m) (by omega))).2.1 hc.symm.inv_right
      have hnc02 : ¬ Commute (blockNeck hg 0 (m + 2) (by omega))
          (rawPantsElem hg ⟨g + (m + 1), by omega⟩ 1) := by
        rw [hpre_eq, hr2_1]; exact not_commute_prefixNeck_handleNeck hg (m := m + 1) (by omega)
      have hnc12 : ¬ Commute (rawPantsElem hg ⟨g + m, by omega⟩ 1)
          (rawPantsElem hg ⟨g + (m + 1), by omega⟩ 1) := by
        rw [hr1_1, hr2_1]; exact not_commute_handleNeck_succ hg hm
      have hne_pre : blockNeck hg 0 (m + 2) (by omega) ≠ 1 := by
        rw [hpre_eq]; exact prefixNeck_ne_one hg (m := m + 1) (by omega)
      refine isRawPantsCCW_iff_of_blockEdge hg ⟨g + m, by omega⟩ ⟨g + (m + 1), by omega⟩
        (by omega) (by omega) hne_pre hr_pos (by linarith) 1 1 hr1_2 (Or.inl hr2_0)
        hnc01 hnc02 hnc12
        (continuous_blockSpanCurve hg (m + 1) (m + 2) (by omega) (by omega) (1 / 4)
          (by norm_num) (by norm_num))
        (fun t ↦ by
          rw [hr1_1, ← blockNeck_single hg ⟨m + 1, by omega⟩]
          exact blockSpanCurve_add_one hg (m + 1) (m + 2) (by omega) (by omega) (1 / 4)
            (by norm_num) (by norm_num) t)
        (continuous_blockSpanCurve hg (m + 2) (m + 3) (by omega) (by omega) (1 / 4)
          (by norm_num) (by norm_num))
        (fun t ↦ by
          rw [hr2_1, ← blockNeck_single hg ⟨m + 2, by omega⟩]
          exact blockSpanCurve_add_one hg (m + 2) (m + 3) (by omega) (by omega) (1 / 4)
            (by norm_num) (by norm_num) t)
        (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockSpanCurve_orb hg (m + 1) (m + 2) (by omega) (by omega) (by norm_num) (by norm_num))
        (blockSpanCurve_orb hg (m + 2) (m + 3) (by omega) (by omega) (by norm_num) (by norm_num))
        (affineChordSep_block_pos hg (by omega) (by omega) (by omega) (by omega) (by norm_num)
          (by norm_num) hr_pos (by linarith) (Nat.zero_le _) le_rfl hr_lt)
        (affineChordSep_block_neg hg (by omega) (by omega) (by omega) (by omega) (by norm_num)
          (by norm_num) hr_pos (by linarith) (Or.inr le_rfl))
        (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) hr_pos (by linarith)
          (Or.inr ⟨Nat.zero_le _, le_rfl, hr_lt⟩)).symm
        (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
          hr_pos (by linarith) (by norm_num) (by norm_num) (Or.inl le_rfl))
        (t₁ := 0) (t₂ := 0)
        (u₁ := 4 * ((m + 1 : ℕ) : ℝ) + 1 / 4) (u₂ := 4 * ((m + 2 : ℕ) : ℝ) + 1 / 4)
        (by have : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 4 ≤ 4 * (m + 1) by omega)
            linarith)
        (by have : 4 * ((m + 1 : ℕ) : ℝ) + 4 = 4 * ((m + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show 4 * (m + 1) + 4 = 4 * (m + 2) by omega)
            linarith)
        (fun v _ _ ↦ by
          by_cases hle : v ≤ 4 * (m + 1)
          · exact Or.inr (by have : (v : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
                             linarith)
          · exact Or.inl (by have : 4 * ((m + 1 : ℕ) : ℝ) + 1 ≤ (v : ℝ) := by
                               exact_mod_cast (show 4 * (m + 1) + 1 ≤ v by omega)
                             linarith))
        (block_zero_mem g (m + 1) (m + 2) (1 / 4)) (blockSpanCurve_zero hg _ _ _ _ _ _ _)
        (by positivity)
        (by have : 4 * ((m + 2 : ℕ) : ℝ) + 4 ≤ (4 * g : ℕ) := by
              exact_mod_cast (show 4 * (m + 2) + 4 ≤ 4 * g by omega)
            linarith)
        (Or.inr (by linarith))
        (block_zero_mem g (m + 2) (m + 3) (1 / 4)) (blockSpanCurve_zero hg _ _ _ _ _ _ _)
        (by decide)
        ⟨fun _ ↦ by decide, fun h ↦ absurd (by rw [h]) hnc02,
         fun h ↦ by
           exfalso
           have h3 := (not_commute_triple_of_mul_eq_one
             (centralPants_mul_eq_one hg (m + 1) (by omega))
             (not_commute_prefixNeck_handleNeck hg (m := m + 1) (by omega))).2.2
           have hr2_2 : rawPantsElem hg ⟨g + (m + 1), by omega⟩ 2 =
               (prefixNeck hg (m + 2) (by omega))⁻¹ := by
             simp only [rawPantsElem, show ¬ g + (m + 1) < g by omega, ↓reduceDIte,
               Nat.add_sub_cancel_left]
           rw [hr2_2, hpre_eq] at h; exact h3 (by rw [h]; exact Commute.refl _)⟩
    have hcentral : ∀ m : ℕ, (hm : m + 2 < g) →
        IsRawPantsCCW hg ⟨g + m, by omega⟩ ↔ IsRawPantsCCW hg ⟨0, by omega⟩ := by
      intro m; induction m with
      | zero => intro _; exact h0_c0.symm
      | succ m ih => intro hm; exact (hcm_succ m (by omega)).symm.trans (ih (by omega))
    -- Step C: handle `m + 1` ↔ central `m` (across `handleNeck (m + 1)`).
    have hmid_handle : ∀ m : ℕ, (hm : m + 2 < g) →
        IsRawPantsCCW hg ⟨m + 1, by omega⟩ ↔ IsRawPantsCCW hg ⟨g + m, by omega⟩ := by
      intro m hm
      have hbn_eq : blockNeck hg (m + 1) (m + 2) (by omega) = handleNeck hg ⟨m + 1, by omega⟩ :=
        blockNeck_single hg ⟨m + 1, by omega⟩
      have hr1_0 : rawPantsElem hg ⟨m + 1, by omega⟩ 0 = handleCuff hg ⟨m + 1, by omega⟩ := by
        simp only [rawPantsElem, show m + 1 < g by omega, ↓reduceDIte]
      have hr1_2 : rawPantsElem hg ⟨m + 1, by omega⟩ 2 =
          (blockNeck hg (m + 1) (m + 2) (by omega))⁻¹ := by
        simp only [rawPantsElem, show m + 1 < g by omega, ↓reduceDIte, hbn_eq]
      have hr2_0 : rawPantsElem hg ⟨g + m, by omega⟩ 0 = prefixNeck hg m (by omega) := by
        simp only [rawPantsElem, show ¬ g + m < g by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hr2_1 : rawPantsElem hg ⟨g + m, by omega⟩ 1 =
          blockNeck hg (m + 1) (m + 2) (by omega) := by
        simp only [rawPantsElem, show ¬ g + m < g by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, hbn_eq]
      have hr_pos : 0 < prefixRadius m := prefixRadius_pos m
      have hr_lt : prefixRadius m < 1 / 4 := prefixRadius_lt_quarter m
      have hnc01 : ¬ Commute (blockNeck hg (m + 1) (m + 2) (by omega))
          (rawPantsElem hg ⟨m + 1, by omega⟩ 0) := by
        rw [hbn_eq, hr1_0]; exact not_commute_handleNeck_handleCuff hg ⟨m + 1, by omega⟩
      have hnc02 : ¬ Commute (blockNeck hg (m + 1) (m + 2) (by omega))
          (rawPantsElem hg ⟨g + m, by omega⟩ 0) := by
        rw [hbn_eq, hr2_0]; exact fun hc ↦ not_commute_prefixNeck_handleNeck hg hm hc.symm
      have hnc12 : ¬ Commute (rawPantsElem hg ⟨m + 1, by omega⟩ 0)
          (rawPantsElem hg ⟨g + m, by omega⟩ 0) := by
        rw [hr1_0, hr2_0, ← blockNeck_zero_eq_prefixNeck hg m (by omega)]
        exact not_commute_handleCuff_blockNeck hg ⟨m + 1, by omega⟩ (by omega) (by omega)
          (Or.inr le_rfl)
      refine isRawPantsCCW_iff_of_blockEdge hg ⟨m + 1, by omega⟩ ⟨g + m, by omega⟩
        (by omega) (by omega) (hbn_eq ▸ handleNeck_ne_one hg ⟨m + 1, by omega⟩)
        (ε := 1 / 4) (by norm_num) (by norm_num) 0 0 hr1_2 (Or.inr (Or.inl hr2_1))
        hnc01 hnc02 hnc12
        (continuous_handleCuffCurve hg ⟨m + 1, by omega⟩)
        (fun t ↦ by rw [hr1_0]; exact handleCuffCurve_add_one hg ⟨m + 1, by omega⟩ t)
        (continuous_blockSpanCurve hg 0 (m + 1) (by omega) (by omega) (prefixRadius m)
          hr_pos (by linarith))
        (fun t ↦ by
          rw [hr2_0, ← blockNeck_zero_eq_prefixNeck hg m (by omega)]
          exact blockSpanCurve_add_one hg 0 (m + 1) (by omega) (by omega) (prefixRadius m)
            hr_pos (by linarith) t)
        (handleCuffFootprint_nonVertex hg _) (handleCuffFootprint_pair_mem hg _)
        (blockFootprint_nonVertex hg (by omega) (by omega) hr_pos (by linarith))
        (blockFootprint_pair_mem hg (by omega) (by omega) hr_pos (by linarith))
        (handleCuffCurve_orb hg _)
        (blockSpanCurve_orb hg 0 (m + 1) (by omega) (by omega) hr_pos (by linarith))
        (affineChordSep_handleCuff_pos hg ⟨m + 1, by omega⟩ (by omega) (by omega) (by norm_num)
          (by norm_num) le_rfl (by dsimp; omega))
        (affineChordSep_block_neg hg (by omega) (by omega) (by omega) (by omega) hr_pos
          (by linarith) (by norm_num) (by norm_num) (Or.inl le_rfl))
        (disjoint_handleCuffFootprint_blockFootprint hg ⟨m + 1, by omega⟩ (by omega) (by omega)
          (by norm_num) (by norm_num)).symm
        (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
          hr_pos (by linarith) (by norm_num) (by norm_num) (Or.inl le_rfl)).symm
        (t₁ := 0) (t₂ := 0) (u₁ := 4 * ((m + 1 : ℕ) : ℝ) + 1 / 2) (u₂ := prefixRadius m)
        (by linarith)
        (by have : 4 * ((m + 1 : ℕ) : ℝ) + 4 = 4 * ((m + 2 : ℕ) : ℝ) :=
              (by exact_mod_cast (show 4 * (m + 1) + 4 = 4 * (m + 2) by omega))
            linarith)
        (fun v hv1 _ ↦ Or.inl (by
          have : 4 * ((m + 1 : ℕ) : ℝ) + 1 ≤ (v : ℝ) := (by exact_mod_cast hv1); linarith))
        (handleCuff_zero_mem g ⟨m + 1, by omega⟩) (handleCuffCurve_zero hg ⟨m + 1, by omega⟩)
        hr_pos.le
        (by have : (12 : ℝ) ≤ (4 * g : ℕ) := (by exact_mod_cast (show 12 ≤ 4 * g by omega))
            linarith)
        (Or.inl (by have : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) :=
                      (by exact_mod_cast (show 4 ≤ 4 * (m + 1) by omega))
                    linarith))
        (by simpa using block_zero_mem g 0 (m + 1) (prefixRadius m))
        (by rw [blockSpanCurve_zero]; norm_num) (by decide)
        ⟨fun h ↦ absurd (by rw [h]) hnc02, fun _ ↦ by decide,
         fun h ↦ by
           exfalso
           have h3 := (not_commute_triple_of_mul_eq_one (centralPants_mul_eq_one hg m (by omega))
             (not_commute_prefixNeck_handleNeck hg hm)).2.1
           have hr2_2 : rawPantsElem hg ⟨g + m, by omega⟩ 2 =
               (prefixNeck hg (m + 1) (by omega))⁻¹ := by
             simp only [rawPantsElem, show ¬ g + m < g by omega, ↓reduceDIte,
               Nat.add_sub_cancel_left]
           rw [hr2_2, hbn_eq] at h; exact h3 (by rw [h]; exact Commute.refl _)⟩
    -- Step D: central `g - 3` ↔ handle `g - 1` (across `prefixNeck (g - 2)`).
    have hlast_handle : IsRawPantsCCW hg ⟨g + (g - 3), by omega⟩ ↔
        IsRawPantsCCW hg ⟨g - 1, by omega⟩ := by
      have hpre_eq : blockNeck hg 0 (g - 1) (by omega) = prefixNeck hg (g - 2) (by omega) := by
        simpa [show g - 2 + 1 = g - 1 by omega] using
          blockNeck_zero_eq_prefixNeck hg (g - 2) (by omega)
      have hlast_inv : (handleNeck hg ⟨g - 1, by omega⟩)⁻¹ = blockNeck hg 0 (g - 1) (by omega) := by
        rw [handleNeck_last_eq_inv_prefixNeck hg, inv_inv, hpre_eq]
      have hr1_1 : rawPantsElem hg ⟨g + (g - 3), by omega⟩ 1 =
          handleNeck hg ⟨g - 2, by omega⟩ := by
        simp only [rawPantsElem, show ¬ g + (g - 3) < g by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      have hr1_2 : rawPantsElem hg ⟨g + (g - 3), by omega⟩ 2 =
          (blockNeck hg 0 (g - 1) (by omega))⁻¹ := by
        simp only [rawPantsElem, show ¬ g + (g - 3) < g by omega, ↓reduceDIte, hpre_eq]
        congr 2; omega
      have hr2_0 : rawPantsElem hg ⟨g - 1, by omega⟩ 0 = handleCuff hg ⟨g - 1, by omega⟩ := by
        simp only [rawPantsElem, show g - 1 < g by omega, ↓reduceDIte]
      have hr2_2 : rawPantsElem hg ⟨g - 1, by omega⟩ 2 = blockNeck hg 0 (g - 1) (by omega) := by
        simp only [rawPantsElem, show g - 1 < g by omega, ↓reduceDIte, hlast_inv]
      have hr_pos : 0 < prefixRadius (g - 2) := prefixRadius_pos (g - 2)
      have hr_lt : prefixRadius (g - 2) < 1 / 4 := prefixRadius_lt_quarter (g - 2)
      have hnc01 : ¬ Commute (blockNeck hg 0 (g - 1) (by omega))
          (rawPantsElem hg ⟨g + (g - 3), by omega⟩ 1) := by
        rw [hpre_eq, hr1_1]
        intro hc
        have h3 := (not_commute_triple_of_mul_eq_one
          (centralPants_mul_eq_one hg (g - 3) (by omega))
          (not_commute_prefixNeck_handleNeck hg (m := g - 3) (by omega))).2.1
        have h3' : ∀ k (hk : k < g), k = g - 3 + 1 →
            ¬ Commute (handleNeck hg ⟨k, hk⟩) (prefixNeck hg k hk)⁻¹ := fun k hk hke ↦ by
          subst hke; exact h3
        exact h3' (g - 2) (by omega) (by omega) hc.symm.inv_right
      have hnc02 : ¬ Commute (blockNeck hg 0 (g - 1) (by omega))
          (rawPantsElem hg ⟨g - 1, by omega⟩ 0) := by
        rw [hr2_0]
        exact fun hc ↦ not_commute_handleCuff_blockNeck hg ⟨g - 1, by omega⟩
          (a := 0) (b := g - 1) (by omega) (by omega) (Or.inr le_rfl) hc.symm
      have hnc12 : ¬ Commute (rawPantsElem hg ⟨g + (g - 3), by omega⟩ 1)
          (rawPantsElem hg ⟨g - 1, by omega⟩ 0) := by
        rw [hr1_1, hr2_0, ← blockNeck_single hg ⟨g - 2, by omega⟩]
        exact fun hc ↦ not_commute_handleCuff_blockNeck hg ⟨g - 1, by omega⟩
          (a := g - 2) (b := g - 2 + 1) (by omega) (by omega)
          (Or.inr (by dsimp; omega)) hc.symm
      have hne_pre : blockNeck hg 0 (g - 1) (by omega) ≠ 1 := by
        rw [hpre_eq]; exact prefixNeck_ne_one hg (m := g - 2) (by omega)
      refine isRawPantsCCW_iff_of_blockEdge hg ⟨g + (g - 3), by omega⟩ ⟨g - 1, by omega⟩
        (by omega) (by omega) hne_pre hr_pos (by linarith) 1 0 hr1_2 (Or.inr (Or.inr hr2_2))
        hnc01 hnc02 hnc12
        (continuous_blockSpanCurve hg (g - 2) (g - 1) (by omega) (by omega) (1 / 4)
          (by norm_num) (by norm_num))
        (fun t ↦ by
          rw [hr1_1, ← blockNeck_single hg ⟨g - 2, by omega⟩]
          have h1 := blockSpanCurve_add_one hg (g - 2) (g - 1) (by omega) (by omega) (1 / 4)
            (by norm_num) (by norm_num) t
          simpa only [show g - 2 + 1 = g - 1 by omega] using h1)
        (continuous_handleCuffCurve hg ⟨g - 1, by omega⟩)
        (fun t ↦ by rw [hr2_0]; exact handleCuffCurve_add_one hg ⟨g - 1, by omega⟩ t)
        (blockFootprint_nonVertex hg (by omega) (by omega) (by norm_num) (by norm_num))
        (blockFootprint_pair_mem hg (by omega) (by omega) (by norm_num) (by norm_num))
        (handleCuffFootprint_nonVertex hg _) (handleCuffFootprint_pair_mem hg _)
        (blockSpanCurve_orb hg (g - 2) (g - 1) (by omega) (by omega) (by norm_num) (by norm_num))
        (handleCuffCurve_orb hg _)
        (affineChordSep_block_pos hg (by omega) (by omega) (by omega) (by omega) (by norm_num)
          (by norm_num) hr_pos (by linarith) (Nat.zero_le _) le_rfl hr_lt)
        (affineChordSep_handleCuff_neg hg ⟨g - 1, by omega⟩ (by omega) (by omega) hr_pos
          (by linarith) (Or.inr le_rfl))
        (disjoint_blockFootprint hg (by omega) (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) hr_pos (by linarith)
          (Or.inr ⟨Nat.zero_le _, le_rfl, hr_lt⟩)).symm
        (disjoint_handleCuffFootprint_blockFootprint hg ⟨g - 1, by omega⟩ (by omega) (by omega)
          hr_pos (by linarith)).symm
        (t₁ := 0) (t₂ := 0)
        (u₁ := 4 * ((g - 2 : ℕ) : ℝ) + 1 / 4) (u₂ := 4 * ((g - 1 : ℕ) : ℝ) + 1 / 2)
        (by have : (4 : ℝ) ≤ 4 * ((g - 2 : ℕ) : ℝ) :=
              (by exact_mod_cast (show 4 ≤ 4 * (g - 2) by omega))
            linarith)
        (by have : 4 * ((g - 2 : ℕ) : ℝ) + 4 = 4 * ((g - 1 : ℕ) : ℝ) :=
              (by exact_mod_cast (show 4 * (g - 2) + 4 = 4 * (g - 1) by omega))
            linarith)
        (fun v _ _ ↦ by
          by_cases hle : v ≤ 4 * (g - 2)
          · exact Or.inr (by have : (v : ℝ) ≤ 4 * ((g - 2 : ℕ) : ℝ) := (by exact_mod_cast hle)
                             linarith)
          · exact Or.inl (by have : 4 * ((g - 2 : ℕ) : ℝ) + 1 ≤ (v : ℝ) :=
                               (by exact_mod_cast (show 4 * (g - 2) + 1 ≤ v by omega))
                             linarith))
        (block_zero_mem g (g - 2) (g - 1) (1 / 4)) (blockSpanCurve_zero hg _ _ _ _ _ _ _)
        (by positivity)
        (by have : 4 * ((g - 1 : ℕ) : ℝ) + 4 = (4 * g : ℕ) :=
              (by exact_mod_cast (show 4 * (g - 1) + 4 = 4 * g by omega))
            linarith)
        (Or.inr (by linarith))
        (handleCuff_zero_mem g ⟨g - 1, by omega⟩) (handleCuffCurve_zero hg ⟨g - 1, by omega⟩)
        (by decide)
        ⟨fun h ↦ absurd (by rw [h]) hnc02,
         fun h ↦ by
           exfalso; simp only [rawPantsElem, show g - 1 < g by omega, ↓reduceDIte] at h
           exact (not_commute_triple_of_mul_eq_one (handlePants_mul_eq_one hg ⟨g - 1, by omega⟩)
             (not_commute_handleCuff_handleCuffConj hg ⟨g - 1, by omega⟩)).2.1
             (by rw [hlast_inv, ← h]; exact Commute.refl _),
         fun _ ↦ by decide⟩
    -- Assemble all `j : Fin (2 * g - 2)`:
    by_cases hlt : j.val < g
    · by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
      · by_cases hjlast : j.val = g - 1
        · rw [show j = ⟨g - 1, by omega⟩ from Fin.ext hjlast]
          exact hlast_handle.symm.trans (hcentral (g - 3) (by omega))
        · have hm : (j.val - 1) + 2 < g := by omega
          rw [show j = ⟨(j.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact (hmid_handle (j.val - 1) hm).trans (hcentral (j.val - 1) hm)
    · have hm : (j.val - g) + 2 < g := by omega
      rw [show j = ⟨g + (j.val - g), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hcentral (j.val - g) hm

/-! ### 3. Uniformly Counterclockwise Pants Boundary Generators -/

/-- Reversing slot order on `Fin 3` (`0 ↔ 2`, `1 ↔ 1`). -/
def flipSlot (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-- Unfolding lemma for `flipSlot`. -/
theorem flipSlot_def (k : Fin 3) :
    flipSlot k = match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 := by rfl

/-- `flipSlot` is involutive. -/
@[simp]
theorem flipSlot_flipSlot (k : Fin 3) : flipSlot (flipSlot k) = k := by
  fin_cases k <;> rfl

/-- Uniformly counterclockwise-oriented boundary generators `pantsGen hg j k` of all `2g - 2`
standard pairs of pants on `HyperbolicSurface hg`, normalized so that
`pantsGen hg j 2 * pantsGen hg j 1 * pantsGen hg j 0 = 1` and their hyperbolic axes form an
`IsCCWInwardTriple`. -/
def pantsGen {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    hyperbolicSurfaceGroup hg :=
  by
    classical
    exact if IsRawPantsCCW hg ⟨0, by omega⟩ then (rawPantsElem hg j (flipSlot k))⁻¹
      else rawPantsElem hg j k

/-- Unfolding lemma for `pantsGen` when raw pants `0` is CCW. -/
theorem pantsGen_of_ccw {g : ℕ} (hg : 2 ≤ g) (h : IsRawPantsCCW hg ⟨0, by omega⟩)
    (j : Fin (2 * g - 2)) (k : Fin 3) :
    pantsGen hg j k = (rawPantsElem hg j (flipSlot k))⁻¹ := by
  classical
  simp [pantsGen, h]

/-- Unfolding lemma for `pantsGen` when raw pants `0` is CW. -/
theorem pantsGen_of_not_ccw {g : ℕ} (hg : 2 ≤ g) (h : ¬ IsRawPantsCCW hg ⟨0, by omega⟩)
    (j : Fin (2 * g - 2)) (k : Fin 3) :
    pantsGen hg j k = rawPantsElem hg j k := by
  classical
  simp [pantsGen, h]

/-- Every uniformly oriented pants boundary generator is nontrivial. -/
theorem pantsGen_ne_one {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    pantsGen hg j k ≠ 1 := by
  by_cases h : IsRawPantsCCW hg ⟨0, by omega⟩
  · rw [pantsGen_of_ccw hg h]; exact inv_ne_one.2 (rawPantsElem_ne_one hg j (flipSlot k))
  · rw [pantsGen_of_not_ccw hg h]; exact rawPantsElem_ne_one hg j k

/-- Every uniformly oriented pants boundary generator is hyperbolic. -/
theorem pantsGen_isHyperbolic {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    IsHyperbolic (pantsGen hg j k : PSL(2, ℝ)) :=
  isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (pantsGen_ne_one hg j k)

/-- Every uniformly oriented pants triple satisfies `g₂ * g₁ * g₀ = 1`. -/
theorem pantsGen_mul_eq_one {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    pantsGen hg j 2 * pantsGen hg j 1 * pantsGen hg j 0 = 1 := by
  by_cases h : IsRawPantsCCW hg ⟨0, by omega⟩
  · rw [pantsGen_of_ccw hg h, pantsGen_of_ccw hg h, pantsGen_of_ccw hg h]
    have hm := congrArg Inv.inv (rawPantsElem_mul_eq_one hg j)
    simpa [flipSlot, mul_inv_rev, mul_assoc] using hm
  · rw [pantsGen_of_not_ccw hg h, pantsGen_of_not_ccw hg h, pantsGen_of_not_ccw hg h]
    exact rawPantsElem_mul_eq_one hg j

/-- **Uniform CCW inward orientation**: for every standard pair of pants `j : Fin (2 * g - 2)`,
the hyperbolic axes of `(pantsGen hg j 0, pantsGen hg j 1, pantsGen hg j 2)` form an
`IsCCWInwardTriple`. -/
theorem pantsGen_isCCW {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    IsCCWInwardTriple
      (hyperbolicAxis (pantsGen_isHyperbolic hg j 0))
      (hyperbolicAxis (pantsGen_isHyperbolic hg j 1))
      (hyperbolicAxis (pantsGen_isHyperbolic hg j 2)) := by
  have hcast_end : ∀ {x y : hyperbolicSurfaceGroup hg} (hx : x ≠ 1) (hy : y ≠ 1), x = y →
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx) •
          ((0 : ℝ) : OnePoint ℝ) =
        hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy) •
          ((0 : ℝ) : OnePoint ℝ) ∧
      hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hx) • (∞ : OnePoint ℝ) =
        hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hy) •
          (∞ : OnePoint ℝ) := by
    intro _ _ _ _ e; subst e; exact ⟨rfl, rfl⟩
  by_cases h : IsRawPantsCCW hg ⟨0, by omega⟩
  · have hj : IsRawPantsCCW hg j := (isRawPantsCCW_iff_zero hg j).2 h
    have h0 := hcast_end (pantsGen_ne_one hg j 0) (inv_ne_one.2 (rawPantsElem_ne_one hg j 2))
      (pantsGen_of_ccw hg h j 0)
    have h1 := hcast_end (pantsGen_ne_one hg j 1) (inv_ne_one.2 (rawPantsElem_ne_one hg j 1))
      (pantsGen_of_ccw hg h j 1)
    have h2 := hcast_end (pantsGen_ne_one hg j 2) (inv_ne_one.2 (rawPantsElem_ne_one hg j 0))
      (pantsGen_of_ccw hg h j 2)
    have he0 := hyperbolicAxis_inv_endpoints
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2))
    have he1 := hyperbolicAxis_inv_endpoints
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1))
    have he2 := hyperbolicAxis_inv_endpoints
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0))
    exact isCCWInwardTriple_of_endpoints_eq
      (h0.1.trans he0.1) (h0.2.trans he0.2)
      (h1.1.trans he1.1) (h1.2.trans he1.2)
      (h2.1.trans he2.1) (h2.2.trans he2.2) hj
  · have hj : ¬ IsRawPantsCCW hg j := fun hc ↦ h ((isRawPantsCCW_iff_zero hg j).1 hc)
    have hdic := (isCCWInwardTriple_mul_pslS_dichotomy
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2))
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1))
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0))
      (by simpa [Subgroup.coe_mul] using congrArg Subtype.val (rawPantsElem_mul_eq_one hg j))
      (areNonSeparatingTriple_reverse (rawPantsElem_areNonSeparatingTriple hg j))).1
    have hcw := hdic.resolve_left hj
    have hinv_pslS : ∀ {x : PSL(2, ℝ)} (hx : IsHyperbolic x),
        hyperbolicAxis hx • ((0 : ℝ) : OnePoint ℝ) =
          (hyperbolicAxis (isHyperbolic_inv_iff.2 hx) * pslS) • ((0 : ℝ) : OnePoint ℝ) ∧
        hyperbolicAxis hx • (∞ : OnePoint ℝ) =
          (hyperbolicAxis (isHyperbolic_inv_iff.2 hx) * pslS) • (∞ : OnePoint ℝ) := fun hx ↦ by
      obtain ⟨ha, hb⟩ := hyperbolicAxis_inv_endpoints hx
      exact ⟨by rw [mul_smul, pslS_smul_zero, hb, mul_smul, pslS_smul_infty],
             by rw [mul_smul, pslS_smul_infty, ha, mul_smul, pslS_smul_zero]⟩
    have h0 := hcast_end (pantsGen_ne_one hg j 0) (rawPantsElem_ne_one hg j 0)
      (pantsGen_of_not_ccw hg h j 0)
    have h1 := hcast_end (pantsGen_ne_one hg j 1) (rawPantsElem_ne_one hg j 1)
      (pantsGen_of_not_ccw hg h j 1)
    have h2 := hcast_end (pantsGen_ne_one hg j 2) (rawPantsElem_ne_one hg j 2)
      (pantsGen_of_not_ccw hg h j 2)
    have he0 := hinv_pslS
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 0))
    have he1 := hinv_pslS
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 1))
    have he2 := hinv_pslS
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (rawPantsElem_ne_one hg j 2))
    exact isCCWInwardTriple_of_endpoints_eq
      (h0.1.trans he0.1) (h0.2.trans he0.2)
      (h1.1.trans he1.1) (h1.2.trans he1.2)
      (h2.1.trans he2.1) (h2.2.trans he2.2) hcw

end UniformHandedness

end TauCeti.UpperHalfPlane
