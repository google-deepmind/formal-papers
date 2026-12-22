module

public import PaperLib.Probability.Ergodic.Riesz.L1Space
public import PaperLib.Probability.Ergodic.Riesz.UniversalRpow

/-!
# Riesz-Space $L^p(T)$ Spaces ($1 \le p < \infty$)

Following Azouzi and Trabelsi (*$L_p$-spaces with respect to conditional expectation on Riesz
spaces*, J. Math. Anal. Appl. 447 (2017), 798–816), for a conditional Riesz triple `(E, e, T)`
with universal completion `E^u = UniversalCompletion e hT.nonneg_unit`, this module defines the
vector-valued $L^p(T)$ spaces (`hT.lpSpace p`) and $E^u$-valued norms (`hT.lpNorm p`):

- For `1 ≤ p`, `hT.lpSpace p` consists of all `f : E^u` with `univRpow e |f| p ∈ hT.l1Cone`,
  equipped with `hT.lpNorm p f = univRpow e (hT.extCondExpPos (univRpow e |f| p)) (1 / p)`.
- At `p = 1`, `hT.lpSpace 1 = hT.l1Space` and `hT.lpNorm 1 f.1 = (hT.extCondExp |f|).1`.

## Main declarations

- `VectorLattice.ConditionalRieszTriple.lpSpace`,
  `VectorLattice.ConditionalRieszTriple.mem_lpSpace_iff`,
  `VectorLattice.ConditionalRieszTriple.lpSpace_one_eq`,
  `VectorLattice.ConditionalRieszTriple.lpNorm`,
  `VectorLattice.ConditionalRieszTriple.lpNorm_def`,
  `VectorLattice.ConditionalRieszTriple.lpNorm_nonneg`,
  `VectorLattice.ConditionalRieszTriple.lpNorm_one_of_nonneg`,
  `VectorLattice.ConditionalRieszTriple.lpNorm_one_eq_extCondExp_abs`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

section LpSpace

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

/-- The vector-valued $L^p(T)$ space (`1 ≤ p`) of a conditional Riesz triple `(E, e, T)`,
consisting of all `f : UniversalCompletion e hT.nonneg_unit` with `univRpow e |f| p ∈ hT.l1Cone`. -/
def ConditionalRieszTriple.lpSpace (hT : ConditionalRieszTriple E e T) (p : ℝ) :
    Submodule ℝ (UniversalCompletion e hT.nonneg_unit) where
  carrier := {f | 1 ≤ p → univRpow e |f| p ∈ hT.l1Cone}
  zero_mem' hp := by
    rw [abs_zero, univRpow_zero hT.nonneg_unit (zero_lt_one.trans_le hp)]
    exact ConditionalRieszTriple.zero_mem_l1Cone hT
  add_mem' {f g} hf hg hp := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have h2_mem : ((2 : ℝ) ^ (p - 1)) • (univRpow e |f| p + univRpow e |g| p) ∈ hT.l1Cone :=
      (ConditionalRieszTriple.extCondExpPos_smul hT (Real.rpow_nonneg zero_le_two _)
        (ConditionalRieszTriple.extCondExpPos_add hT (hf hp) (hg hp)).1).1
    exact ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (univRpow_nonneg hT.nonneg_unit (abs_nonneg _) hp0)
      ((univRpow_mono hT.nonneg_unit (abs_nonneg _) (abs_add_le f g) hp0).trans
        (univRpow_add_le_rpow_two hT.nonneg_unit (abs_nonneg f) (abs_nonneg g) hp))
      h2_mem
  smul_mem' r {f} hf := by
    change 1 ≤ p → univRpow e |r • f| p ∈ hT.l1Cone
    intro hp
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    change 1 ≤ p → univRpow e |f| p ∈ hT.l1Cone at hf
    rw [abs_smul, univRpow_smul hT.nonneg_unit (abs_nonneg r) (abs_nonneg f) hp0]
    exact (ConditionalRieszTriple.extCondExpPos_smul hT (Real.rpow_nonneg (abs_nonneg r) p)
      (hf hp)).1

/-- Membership characterization of `hT.lpSpace p` for `1 ≤ p`. -/
@[simp, grind =]
lemma ConditionalRieszTriple.mem_lpSpace_iff (hT : ConditionalRieszTriple E e T) {p : ℝ}
    (hp : 1 ≤ p) {f : UniversalCompletion e hT.nonneg_unit} :
    f ∈ hT.lpSpace p ↔ univRpow e |f| p ∈ hT.l1Cone :=
  ⟨fun h ↦ h hp, fun h _ ↦ h⟩

/-- For `p = 1`, `hT.lpSpace 1` coincides with `hT.l1Space`. -/
@[simp]
theorem ConditionalRieszTriple.lpSpace_one_eq (hT : ConditionalRieszTriple E e T) :
    hT.lpSpace 1 = hT.l1Space := by
  ext f
  rw [ConditionalRieszTriple.mem_lpSpace_iff hT le_rfl,
    univRpow_one hT.nonneg_unit (abs_nonneg f), ConditionalRieszTriple.mem_l1Space_iff]

/-- The `E^u`-valued $L^p(T)$ norm `‖f‖_{T, p} = (T̂₊(|f|^p))^{1/p}`. -/
noncomputable def ConditionalRieszTriple.lpNorm (hT : ConditionalRieszTriple E e T) (p : ℝ)
    (f : UniversalCompletion e hT.nonneg_unit) : UniversalCompletion e hT.nonneg_unit :=
  univRpow e (hT.extCondExpPos (univRpow e |f| p)) (1 / p)

/-- Definitional unfolding of `ConditionalRieszTriple.lpNorm`. -/
lemma ConditionalRieszTriple.lpNorm_def (hT : ConditionalRieszTriple E e T) (p : ℝ)
    (f : UniversalCompletion e hT.nonneg_unit) :
    hT.lpNorm p f = univRpow e (hT.extCondExpPos (univRpow e |f| p)) (1 / p) := rfl

/-- Nonnegativity of `hT.lpNorm p f` for `1 ≤ p` and `f ∈ hT.lpSpace p`. -/
theorem ConditionalRieszTriple.lpNorm_nonneg (hT : ConditionalRieszTriple E e T) {p : ℝ}
    (hp : 1 ≤ p) {f : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lpSpace p) :
    0 ≤ hT.lpNorm p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmem : univRpow e |f| p ∈ hT.l1Cone := (ConditionalRieszTriple.mem_lpSpace_iff hT hp).mp hf
  exact univRpow_nonneg hT.nonneg_unit
    (ConditionalRieszTriple.extCondExpPos_nonneg hT hmem) (one_div_pos.mpr hp0)

/-- For `0 ≤ f` in `hT.l1Space`, `hT.lpNorm 1 f = (hT.extCondExp f).1`. -/
theorem ConditionalRieszTriple.lpNorm_one_of_nonneg (hT : ConditionalRieszTriple E e T)
    {f : ↥hT.l1Space} (hf : 0 ≤ f) :
    hT.lpNorm 1 f.val = (hT.extCondExp f).val := by
  have hf0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ f.val := hf
  have hf_cone : f.val ∈ hT.l1Cone := by
    have h2 := f.property
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hf0] at h2
    exact h2
  dsimp only [ConditionalRieszTriple.lpNorm]
  rw [one_div_one, abs_of_nonneg hf0, univRpow_one hT.nonneg_unit hf0,
    univRpow_one hT.nonneg_unit (ConditionalRieszTriple.extCondExpPos_nonneg hT hf_cone),
    ConditionalRieszTriple.extCondExp_of_nonneg hT hf]

/-- For every `f : ↥hT.l1Space`, `hT.lpNorm 1 f.1 = (hT.extCondExp |f|).1`. -/
theorem ConditionalRieszTriple.lpNorm_one_eq_extCondExp_abs (hT : ConditionalRieszTriple E e T)
    (f : ↥hT.l1Space) :
    hT.lpNorm 1 f.val = (hT.extCondExp |f|).val := by
  have h := ConditionalRieszTriple.lpNorm_one_of_nonneg hT (abs_nonneg f)
  have habs_val : (|f| : ↥hT.l1Space).val = |f.val| := rfl
  rw [habs_val] at h
  have hnorm_abs : hT.lpNorm 1 |f.val| = hT.lpNorm 1 f.val := by
    dsimp only [ConditionalRieszTriple.lpNorm]
    rw [abs_abs]
  exact hnorm_abs.symm.trans h

end LpSpace

end VectorLattice
