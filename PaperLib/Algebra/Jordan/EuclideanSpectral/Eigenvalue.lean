module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Frames
public import PaperLib.Optimization.VariationalAnalysis.OrderStatisticSubdiff

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity

/-!
# Ordered Eigenvalue Map, Majorization, Lipschitzness, and Directional Derivatives

Spectral eigenvalue analysis on finite-dimensional Euclidean Jordan algebras `J` equipped with the
canonical trace inner product `[IsCanonicalTraceInner J]` (Faraut–Korányi, *Analysis on Symmetric
Cones*; Baes, *Convexity and Differentiability Properties of Spectral Functions and Spectral
Mappings on Euclidean Jordan Algebras*; Gowda; Lourenço–Takeda):

1. **Idempotent inner products, `PeirceOne` canonical trace inner product, and `eigvals`**:
   - For any two idempotents `c, d : J`,
     `⟪c, d⟫_ℝ = ‖peirceProjOne ℝ c d‖ ^ 2 + (1 / 2) * ‖peirceProjHalf ℝ c d‖ ^ 2 ≥ 0`, yielding
     `IsCanonicalTraceInner (PeirceOne hc)` for every idempotent `c`.
   - The ordered eigenvalue map `eigvals : J → EuclideanSpace ℝ (Fin (jordanRank J))` satisfies
     frame independence (`eigvals_eq_diag_of_mem_frames`), `eigvals_Diag`, `norm_eigvals`,
     `sum_eigvals`, positive homogeneity, negation reversal, identity shifts, and invariance under
     unital Jordan algebra automorphisms (`eigvals_map_of_jordanAut`).
2. **Diagonal majorization, Fan–Theobald–von Neumann inequality, and `1`-Lipschitzness**:
   - Doubly stochasticity of `(⟪F.idem i, G.idem j⟫_ℝ)_{i,j}` yields Gowda's diagonal
     majorization `diag_majorizedBy_eigvals` (`diag x F ≺ eigvals x`) and permutation-orbit
     convex-hull membership `diag_mem_convexHull_perm_eigvals`.
   - Abel summation from diagonal majorization yields the Fan–Theobald–von Neumann inequality
     `inner_le_inner_eigvals` (`⟪x, y⟫_ℝ ≤ ⟪eigvals x, eigvals y⟫_ℝ`) and `1`-Lipschitzness
     `norm_eigvals_sub_le` / `lipschitzWith_one_eigvals`.
3. **Spectral blocks, Baes's directional derivative, Bouligand remainder, and block majorization**:
   - Eigenvalue blocks `eigvalBlock`, relative indices `relIndex`, frame-independent spectral
     idempotents `spectralIdem`, and `jordanRank (PeirceOne (spectralIdem_isIdempotent x p)) =
     (eigvalBlock x p).card`.
   - Using the inner-derivation exponential automorphism `exp(-D(z))` to eliminate off-diagonal
     Peirce perturbations to second order, we prove the quadratic remainder bound
     `exists_quadratic_remainder_eigvalsDirDeriv`, the Bouligand uniform first-order limit
     `isLittleO_eigvals_sub_dirDeriv` / `tendsto_inv_norm_smul_eigvals_sub_dirDeriv`, Baes's
     directional derivative theorem `tendsto_eigvals_dirDeriv` / `tendsto_eigvals_apply_dirDeriv`,
     and stabilizer-orbit convex-hull containment `diag_mem_convexHull_stabPerm_eigvalsDirDeriv`.
4. **Concrete `[Nontrivial]` witnesses**: explicit evaluation of `eigvals` and `eigvalsDirDeriv`
   on `DiagJordan 2`.

## Main declarations

- `CommJordan.inner_isIdempotentElem_eq_norm_sq_peirceProj`,
  `CommJordan.inner_nonneg_of_isIdempotentElem`, `CommJordan.PeirceOne.instIsCanonicalTraceInner`
- `CommJordan.eigvals`, `CommJordan.eigvals_antitone`, `CommJordan.eigvals_eq_diag_of_mem_frames`,
  `CommJordan.eigvals_Diag`, `CommJordan.norm_eigvals`, `CommJordan.sum_eigvals`,
  `CommJordan.eigvals_smul_nonneg`, `CommJordan.eigvals_neg`, `CommJordan.eigvals_add_smul_one`,
  `CommJordan.eigvals_map_of_jordanAut`
- `CommJordan.diag_majorizedBy_eigvals`, `CommJordan.diag_mem_convexHull_perm_eigvals`,
  `CommJordan.inner_le_inner_eigvals`, `CommJordan.norm_eigvals_sub_le`,
  `CommJordan.lipschitzWith_one_eigvals`
- `CommJordan.eigvalBlock`, `CommJordan.relIndex`, `CommJordan.spectralIdem`,
  `CommJordan.jordanRank_peirceOne_spectralIdem`, `CommJordan.quadOpPeirceOne`,
  `CommJordan.eigvalsDirDeriv`
- `CommJordan.exists_quadratic_remainder_eigvalsDirDeriv`,
  `CommJordan.isLittleO_eigvals_sub_dirDeriv`,
  `CommJordan.tendsto_inv_norm_smul_eigvals_sub_dirDeriv`,
  `CommJordan.tendsto_eigvals_dirDeriv`, `CommJordan.tendsto_eigvals_apply_dirDeriv`,
  `CommJordan.diag_mem_convexHull_stabPerm_eigvalsDirDeriv`
- `CommJordan.DiagJordan.eigvals_fin2_witness`, `CommJordan.DiagJordan.eigvalsDirDeriv_one_fin2`
-/

@[expose] public section

open Filter
open scoped InnerProductSpace BigOperators Topology

namespace CommJordan

/-! ### 1. Idempotent inner products, `PeirceOne` trace inner product, and `eigvals` -/

section IdempotentInner

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- For any two idempotents `c, d : J`, their inner product decomposes nonnegatively in the Peirce
decomposition of `c`: `⟪c, d⟫_ℝ = ‖P_1(c) d‖² + (1 / 2) ‖P_{1/2}(c) d‖²`. -/
theorem inner_isIdempotentElem_eq_norm_sq_peirceProj {c d : J}
    (hc : IsIdempotentElem c) (hd : IsIdempotentElem d) :
    ⟪c, d⟫_ℝ = ‖peirceProjOne ℝ c d‖ ^ 2 + (1 / 2 : ℝ) * ‖peirceProjHalf ℝ c d‖ ^ 2 := by
  set d₁ := peirceProjOne ℝ c d
  set d₂ := peirceProjHalf ℝ c d
  set d₀ := peirceProjZero ℝ c d
  have hdd : d = d₁ + d₂ + d₀ := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c d
  have hd1 : d₁ ∈ peirceOne ℝ c := peirceProjOne_mem_peirceOne ℝ hc d
  have hd2 : d₂ ∈ peirceHalf ℝ c := peirceProjHalf_mem_peirceHalf ℝ hc d
  have hd0 : d₀ ∈ peirceZero ℝ c := peirceProjZero_mem_peirceZero ℝ hc d
  have hcd : c * d = d₁ + (1 / 2 : ℝ) • d₂ := by
    conv_lhs => rw [hdd]
    rw [mul_add, mul_add, (mem_peirceOne_iff ℝ).mp hd1, (mem_peirceHalf_iff ℝ).mp hd2,
      (mem_peirceZero_iff ℝ).mp hd0, invOf_eq_inv, one_div, add_zero]
  have o12 : ⟪d₁, d₂⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceHalf c)) d₁ hd1 d₂ hd2
  have o21 : ⟪d₂, d₁⟫_ℝ = 0 := by rw [real_inner_comm, o12]
  have o10 : ⟪d₁, d₀⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero c)) d₁ hd1 d₀ hd0
  have o20 : ⟪d₂, d₀⟫_ℝ = 0 :=
    real_inner_comm d₀ d₂ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceZero_peirceHalf c)) d₀ hd0 d₂ hd2
  calc ⟪c, d⟫_ℝ = ⟪c, d * d⟫_ℝ := by rw [hd.eq]
    _ = ⟪c * d, d⟫_ℝ := (EuclideanJordanAlgebra.inner_mul_left c d d).symm
    _ = ⟪d₁ + (1 / 2 : ℝ) • d₂, d₁ + d₂ + d₀⟫_ℝ := by rw [hcd, ← hdd]
    _ = ⟪d₁, d₁⟫_ℝ + (1 / 2 : ℝ) * ⟪d₂, d₂⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, o12, o21, o10, o20]
        ring
    _ = ‖d₁‖ ^ 2 + (1 / 2 : ℝ) * ‖d₂‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Any two idempotents in a Euclidean Jordan algebra have nonnegative inner product. -/
theorem inner_nonneg_of_isIdempotentElem {c d : J}
    (hc : IsIdempotentElem c) (hd : IsIdempotentElem d) : 0 ≤ ⟪c, d⟫_ℝ := by
  rw [inner_isIdempotentElem_eq_norm_sq_peirceProj hc hd]; positivity

/-- For idempotents `c, d : J`, `⟪1 - c, d⟫_ℝ = 0` holds if and only if `d ∈ peirceOne ℝ c`. -/
theorem inner_one_sub_eq_zero_iff_mem_peirceOne {c d : J}
    (hc : IsIdempotentElem c) (hd : IsIdempotentElem d) :
    ⟪1 - c, d⟫_ℝ = 0 ↔ d ∈ peirceOne ℝ c := by
  have h1c : IsIdempotentElem (1 - c) := isIdempotentElem_one_sub hc
  constructor
  · intro h0
    rw [inner_isIdempotentElem_eq_norm_sq_peirceProj h1c hd] at h0
    have h1 : ‖peirceProjOne ℝ (1 - c) d‖ = 0 := by
      nlinarith [norm_nonneg (peirceProjOne ℝ (1 - c) d), sq_nonneg (‖peirceProjHalf ℝ (1 - c) d‖)]
    have h2 : ‖peirceProjHalf ℝ (1 - c) d‖ = 0 := by
      nlinarith [norm_nonneg (peirceProjHalf ℝ (1 - c) d), sq_nonneg (‖peirceProjOne ℝ (1 - c) d‖)]
    have hdd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (1 - c) d
    rw [norm_eq_zero.mp h1, norm_eq_zero.mp h2, zero_add, zero_add] at hdd
    have hmem0 : d ∈ peirceZero ℝ (1 - c) := hdd ▸ peirceProjZero_mem_peirceZero ℝ h1c d
    rwa [peirceZero_eq_peirceOne_one_sub, sub_sub_cancel] at hmem0
  · intro hmem
    exact inner_eq_zero_of_isIdempotentElem_mul_eq_zero h1c
      (by rw [sub_mul, one_mul, (mem_peirceOne_iff ℝ).mp hmem, sub_self])

/-- A primitive idempotent of `PeirceOne he` remains a primitive idempotent in `J`. -/
theorem isPrimitiveIdempotent_val_of_peirceOne {e : J} {he : IsIdempotentElem e}
    {c : PeirceOne he} (hc : IsPrimitiveIdempotent c) : IsPrimitiveIdempotent c.val := by
  refine ⟨by rw [IsIdempotentElem, ← PeirceOne.mul_val, hc.1.eq],
    fun h0 ↦ hc.2.1 (PeirceOne.ext h0), fun u v hu hv huv hadd ↦ ?_⟩
  have h1e : IsIdempotentElem (1 - e) := isIdempotentElem_one_sub he
  have hsum0 : ⟪1 - e, u⟫_ℝ + ⟪1 - e, v⟫_ℝ = 0 := by
    rw [← inner_add_right, hadd]
    exact (inner_one_sub_eq_zero_iff_mem_peirceOne he
      (by rw [IsIdempotentElem, ← PeirceOne.mul_val, hc.1.eq])).mpr c.mem
  have hu0 : 0 ≤ ⟪1 - e, u⟫_ℝ := inner_nonneg_of_isIdempotentElem h1e hu
  have hv0 : 0 ≤ ⟪1 - e, v⟫_ℝ := inner_nonneg_of_isIdempotentElem h1e hv
  have hu_mem : u ∈ peirceOne ℝ e :=
    (inner_one_sub_eq_zero_iff_mem_peirceOne he hu).mp (by linarith)
  have hv_mem : v ∈ peirceOne ℝ e :=
    (inner_one_sub_eq_zero_iff_mem_peirceOne he hv).mp (by linarith)
  rcases hc.2.2 ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ (PeirceOne.ext hu.eq) (PeirceOne.ext hv.eq)
      (PeirceOne.ext huv) (PeirceOne.ext hadd) with h0 | h0
  · left; exact congrArg PeirceOne.val h0
  · right; exact congrArg PeirceOne.val h0

/-- A primitive idempotent of `J` lying in `peirceOne ℝ e` is primitive in `PeirceOne he`. -/
theorem isPrimitiveIdempotent_peirceOne_of_mem {e c : J} {he : IsIdempotentElem e}
    (hc : IsPrimitiveIdempotent c) (hmem : c ∈ peirceOne ℝ e) :
    IsPrimitiveIdempotent (⟨c, hmem⟩ : PeirceOne he) := by
  refine ⟨PeirceOne.ext hc.1.eq, fun h0 ↦ hc.2.1 (congrArg PeirceOne.val h0),
    fun a b ha hb hab hadd ↦ ?_⟩
  rcases hc.2.2 a.val b.val (by rw [IsIdempotentElem, ← PeirceOne.mul_val, ha.eq])
      (by rw [IsIdempotentElem, ← PeirceOne.mul_val, hb.eq])
      (congrArg PeirceOne.val hab) (congrArg PeirceOne.val hadd) with h0 | h0
  · left; exact PeirceOne.ext h0
  · right; exact PeirceOne.ext h0

/-- Every Peirce `1`-subalgebra of a finite-dimensional Euclidean Jordan algebra with the canonical
trace inner product inherits the canonical trace inner product. -/
instance PeirceOne.instIsCanonicalTraceInner [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]
    {e : J} {he : IsIdempotentElem e} : IsCanonicalTraceInner (PeirceOne he) := by
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  rw [PeirceOne.norm_eq]
  exact norm_eq_one_of_isPrimitiveIdempotent (isPrimitiveIdempotent_val_of_peirceOne hc)

private lemma isIdempotentElem_sum_orthogonal {ι : Type*} {s : Finset ι} {c : ι → J}
    (hc : ∀ i ∈ s, IsIdempotentElem (c i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i * c j = 0) :
    IsIdempotentElem (∑ i ∈ s, c i) := by
  rw [IsIdempotentElem, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact (hc i hi).eq
  · intro j hj hji; exact horth i hi j hj hji.symm
  · intro hi'; exact (hi' hi).elim

private lemma peirceOne_sum_val {e : J} {he : IsIdempotentElem e} {ι : Type*}
    (s : Finset ι) (f : ι → PeirceOne he) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PeirceOne.add_val, ih]

/-- Orthogonal projection `Q_c z` viewed as an element of the Peirce `1`-subalgebra `PeirceOne hc`.
-/
def quadOpPeirceOne {c : J} (hc : IsIdempotentElem c) (z : J) : PeirceOne hc :=
  ⟨quadOp ℝ c z, by rw [← peirceProjOne_eq_quadOp ℝ hc]; exact peirceProjOne_mem_peirceOne ℝ hc z⟩

@[simp, grind =]
theorem quadOpPeirceOne_val {c : J} (hc : IsIdempotentElem c) (z : J) :
    (quadOpPeirceOne hc z).val = quadOp ℝ c z := rfl

theorem quadOpPeirceOne_add {c : J} (hc : IsIdempotentElem c) (z₁ z₂ : J) :
    quadOpPeirceOne hc (z₁ + z₂) = quadOpPeirceOne hc z₁ + quadOpPeirceOne hc z₂ :=
  PeirceOne.ext (map_add (quadOp ℝ c) z₁ z₂)

theorem quadOpPeirceOne_smul {c : J} (hc : IsIdempotentElem c) (a : ℝ) (z : J) :
    quadOpPeirceOne hc (a • z) = a • quadOpPeirceOne hc z :=
  PeirceOne.ext (map_smul (quadOp ℝ c) a z)

/-- `quadOpPeirceOne hc` is contractive: `‖quadOpPeirceOne hc z‖ ≤ ‖z‖`. -/
theorem norm_quadOpPeirceOne_le [FiniteDimensional ℝ J] {c : J} (hc : IsIdempotentElem c)
    (z : J) : ‖quadOpPeirceOne hc z‖ ≤ ‖z‖ := by
  rw [PeirceOne.norm_eq, quadOpPeirceOne_val, quadOp_eq_starProjection_peirceOne hc z]
  exact Submodule.norm_starProjection_apply_le (peirceOne ℝ c) z

end IdempotentInner

section OrderedEigenvalues

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- The **ordered eigenvalue map** `λ : J → EuclideanSpace ℝ (Fin (jordanRank J))`, assigning to
each `x : J` its eigenvalues sorted in nonincreasing order. -/
noncomputable def eigvals (x : J) : EuclideanSpace ℝ (Fin (jordanRank J)) :=
  diag x (frames_nonempty x).choose

theorem eigvals_def (x : J) : eigvals x = diag x (frames_nonempty x).choose := rfl

/-- The coordinates of `eigvals x` are sorted in nonincreasing order (`Antitone`). -/
theorem eigvals_antitone (x : J) : Antitone (eigvals x).ofLp :=
  (frames_nonempty x).choose_spec.2

private lemma eq_of_antitone_of_card_filter_eq {r : ℕ} {u v : Fin r → ℝ}
    (hu : Antitone u) (hv : Antitone v)
    (hcard : ∀ α : ℝ, (Finset.univ.filter fun i ↦ u i = α).card =
      (Finset.univ.filter fun i ↦ v i = α).card) : u = v := by
  classical
  have hge : ∀ t : ℝ, (Finset.univ.filter fun i ↦ t ≤ u i).card =
      (Finset.univ.filter fun i ↦ t ≤ v i).card := fun t ↦ by
    let vals : Finset ℝ := (Finset.univ.image u ∪ Finset.univ.image v).filter (t ≤ ·)
    have hsplit : ∀ w : Fin r → ℝ, (∀ i, w i ∈ Finset.univ.image u ∪ Finset.univ.image v) →
        (Finset.univ.filter fun i ↦ t ≤ w i).card =
          ∑ α ∈ vals, (Finset.univ.filter fun i ↦ w i = α).card := fun w hw ↦ by
      have hbi : (Finset.univ.filter fun i ↦ t ≤ w i) =
          vals.biUnion (fun α ↦ Finset.univ.filter fun i ↦ w i = α) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, vals]
        exact ⟨fun hti ↦ ⟨w i, ⟨hw i, hti⟩, rfl⟩, fun ⟨α, ⟨_, htα⟩, hwi⟩ ↦ hwi ▸ htα⟩
      rw [hbi, Finset.card_biUnion]
      exact fun α _ β _ hαβ ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hαβ (h1.symm.trans h2)
    rw [hsplit u (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))),
      hsplit v (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))]
    exact Finset.sum_congr rfl fun α _ ↦ hcard α
  ext k
  refine le_antisymm ?_ ?_
  · rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hv, ← hge (u k),
      Tuple.lt_card_ge_iff_apply_ge_of_antitone hu]
  · rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hu, hge (v k),
      Tuple.lt_card_ge_iff_apply_ge_of_antitone hv]

/-- Frame independence of `eigvals`: for every ordered spectral Jordan frame `F ∈ frames x`,
`eigvals x = diag x F`. -/
theorem eigvals_eq_diag_of_mem_frames {x : J} {F : JordanFrame J (jordanRank J)}
    (hF : F ∈ frames x) : eigvals x = diag x F := by
  classical
  let G := (frames_nonempty x).choose
  have hG : G ∈ frames x := (frames_nonempty x).choose_spec
  ext k
  change (diag x G).ofLp k = (diag x F).ofLp k
  refine congrFun (eq_of_antitone_of_card_filter_eq hG.2 hF.2 fun α ↦ ?_) k
  have htr := congrArg (jordanTrace J) (spectral_idempotent_sum_eq
    G.idem_isIdempotent G.orthogonal G.sum_eq_one hG.1.symm
    F.idem_isIdempotent F.orthogonal F.sum_eq_one hF.1.symm α)
  simp only [map_sum, jordanTrace_of_isPrimitiveIdempotent (G.isPrimitive _),
    jordanTrace_of_isPrimitiveIdempotent (F.isPrimitive _), Finset.sum_const, nsmul_eq_mul,
    mul_one] at htr
  exact_mod_cast htr

/-- The ordered eigenvalues of `Diag u F` equal the decreasing rearrangement `decSort u.ofLp`. -/
@[simp]
theorem eigvals_Diag (u : EuclideanSpace ℝ (Fin (jordanRank J)))
    (F : JordanFrame J (jordanRank J)) :
    eigvals (Diag u F) = WithLp.toLp 2 (TauCeti.decSort u.ofLp) := by
  let σ : Equiv.Perm (Fin (jordanRank J)) := Tuple.sortDesc u.ofLp
  let F' : JordanFrame J (jordanRank J) := F.reindex σ
  let v : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (TauCeti.decSort u.ofLp)
  have hEq : Diag u F = Diag v F' := by
    simp only [Diag_def, F', JordanFrame.reindex_idem, v, TauCeti.decSort_eq_comp_sortDesc,
      Function.comp_apply]
    exact (Equiv.sum_comp σ fun i ↦ u.ofLp i • F.idem i).symm
  have hdiag : diag (Diag u F) F' = v := by rw [hEq, diag_Diag]
  have hmem : F' ∈ frames (Diag u F) :=
    ⟨by rw [hdiag]; exact hEq, by rw [hdiag]; exact TauCeti.decSort_antitone u.ofLp⟩
  rw [eigvals_eq_diag_of_mem_frames hmem, hdiag]

/-- If a Jordan frame `F` diagonalizes `x`, then `eigvals x` is `decSort (diag x F).ofLp`. -/
theorem eigvals_eq_decSort_diag_of_eq_Diag {x : J} {F : JordanFrame J (jordanRank J)}
    (hx : x = Diag (diag x F) F) :
    eigvals x = WithLp.toLp 2 (TauCeti.decSort (diag x F).ofLp) := by
  conv_lhs => rw [hx]; exact eigvals_Diag (diag x F) F

/-- The Euclidean norm of `eigvals x` equals `‖x‖`. -/
@[simp]
theorem norm_eigvals (x : J) : ‖eigvals x‖ = ‖x‖ := by
  let F := (frames_nonempty x).choose
  rw [eigvals_def]; conv_rhs => rw [(frames_nonempty x).choose_spec.1]
  exact (norm_Diag (diag x F) F).symm

/-- The sum of the eigenvalues of `x` equals the canonical Jordan trace `jordanTrace J x`. -/
@[simp]
theorem sum_eigvals (x : J) : ∑ i, (eigvals x).ofLp i = jordanTrace J x := by
  rw [eigvals_def]
  conv_rhs => rw [(frames_nonempty x).choose_spec.1, Diag_def, jordanTrace_sum_jordanFrame]

@[simp]
theorem eigvals_zero : eigvals (0 : J) = 0 :=
  norm_eq_zero.mp (by rw [norm_eigvals, norm_zero])

@[simp]
theorem eigvals_one : eigvals (1 : J) = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
  obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
  have h1 : (1 : J) = Diag (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) F := by simp [Diag_def, F.sum_eq_one]
  rw [h1, eigvals_Diag]; ext i
  exact congrFun (TauCeti.decSort_eq_self_of_antitone fun _ _ _ ↦ le_rfl) i

/-- Positive homogeneity of `eigvals`: for `a ≥ 0`, `eigvals (a • x) = a • eigvals x`. -/
theorem eigvals_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (x : J) :
    eigvals (a • x) = a • eigvals x := by
  let F := (frames_nonempty x).choose
  have hF : F ∈ frames x := (frames_nonempty x).choose_spec
  have hF' : F ∈ frames (a • x) :=
    ⟨by rw [diag_smul, Diag_smul, ← hF.1], fun i j hij ↦ by
      rw [diag_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hF.2 hij) ha⟩
  rw [eigvals_eq_diag_of_mem_frames hF', diag_smul, eigvals_def]

/-- Negation reverses and negates the ordered eigenvalues:
`(eigvals (-x)).ofLp i = -(eigvals x).ofLp i.rev`. -/
theorem eigvals_neg (x : J) :
    eigvals (-x) = WithLp.toLp 2 fun i ↦ -(eigvals x).ofLp i.rev := by
  let F := (frames_nonempty x).choose
  have hx : -x = Diag (-eigvals x) F := by
    rw [eigvals_def, show -diag x F = (-1 : ℝ) • diag x F by simp, Diag_smul,
      ← (frames_nonempty x).choose_spec.1, neg_one_smul]
  rw [hx, eigvals_Diag]; ext i
  change TauCeti.decSort (-(eigvals x).ofLp) i = -(eigvals x).ofLp i.rev
  rw [TauCeti.decSort_neg, TauCeti.incSort_eq_decSort_rev,
    TauCeti.decSort_eq_self_of_antitone (eigvals_antitone x)]; rfl

@[simp]
theorem eigvals_neg_apply (x : J) (i : Fin (jordanRank J)) :
    (eigvals (-x)).ofLp i = -(eigvals x).ofLp i.rev := by rw [eigvals_neg]

/-- Shifting `x` by `a • 1` shifts every eigenvalue by `a`. -/
theorem eigvals_add_smul_one (x : J) (a : ℝ) :
    eigvals (x + a • (1 : J)) = eigvals x + WithLp.toLp 2 fun _ ↦ a := by
  let F := (frames_nonempty x).choose
  have h1 : (1 : J) = Diag (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) F := by simp [Diag_def, F.sum_eq_one]
  have hx : x + a • (1 : J) = Diag (eigvals x + WithLp.toLp 2 fun _ ↦ a) F := by
    rw [Diag_add, eigvals_def, ← (frames_nonempty x).choose_spec.1]
    congr 1; rw [h1, ← Diag_smul]; congr 1; ext i; simp
  have hanti : Antitone (eigvals x + WithLp.toLp 2 fun _ ↦ a).ofLp := fun i j hij ↦ by
    simp only [WithLp.ofLp_add, Pi.add_apply]; exact add_le_add_left (eigvals_antitone x hij) a
  rw [hx, eigvals_Diag]; ext i
  exact congrFun (TauCeti.decSort_eq_self_of_antitone hanti) i

/-- Any unital Jordan algebra automorphism `Φ : J ≃ₗ[ℝ] J` preserves `eigvals`. -/
theorem eigvals_map_of_jordanAut (Φ : J ≃ₗ[ℝ] J) (h1 : Φ 1 = 1)
    (hmul : ∀ a b : J, Φ (a * b) = Φ a * Φ b) (x : J) :
    eigvals (Φ x) = eigvals x := by
  have hsymm_mul : ∀ a b : J, Φ.symm (a * b) = Φ.symm a * Φ.symm b := fun a b ↦
    Φ.injective (by rw [hmul, Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply])
  have hprim : ∀ {c : J}, IsPrimitiveIdempotent c → IsPrimitiveIdempotent (Φ c) := fun {c} hc ↦ by
    refine ⟨by rw [IsIdempotentElem, ← hmul, hc.1.eq],
      fun h0 ↦ hc.2.1 (Φ.injective (h0.trans (map_zero Φ).symm)), fun a b ha hb hab hadd ↦ ?_⟩
    rcases hc.2.2 (Φ.symm a) (Φ.symm b) (by rw [IsIdempotentElem, ← hsymm_mul, ha.eq])
        (by rw [IsIdempotentElem, ← hsymm_mul, hb.eq]) (by rw [← hsymm_mul, hab, map_zero])
        (by rw [← map_add, hadd, Φ.symm_apply_apply]) with h0 | h0
    · left; exact Φ.symm.injective (h0.trans (map_zero Φ.symm).symm)
    · right; exact Φ.symm.injective (h0.trans (map_zero Φ.symm).symm)
  let F := (frames_nonempty x).choose
  let ΦF : JordanFrame J (jordanRank J) :=
    { idem := fun i ↦ Φ (F.idem i)
      isPrimitive := fun i ↦ hprim (F.isPrimitive i)
      orthogonal := fun i j hij ↦ by dsimp only; rw [← hmul, F.orthogonal hij, map_zero]
      sum_eq_one := by rw [← map_sum, F.sum_eq_one, h1] }
  have hΦx : Φ x = Diag (eigvals x) ΦF := by
    change Φ x = ∑ i, (diag x F).ofLp i • Φ (F.idem i)
    conv_lhs => rw [(frames_nonempty x).choose_spec.1, Diag_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul Φ _ _
  rw [hΦx, eigvals_Diag]; ext i
  exact congrFun (TauCeti.decSort_eq_self_of_antitone (eigvals_antitone x)) i

end OrderedEigenvalues

/-! ### 2. Diagonal majorization, Fan–Theobald–von Neumann inequality, and `1`-Lipschitzness -/

section MajorizationAndLipschitz

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

private lemma card_filter_lt_eq_min {r : ℕ} (k : ℕ) :
    (Finset.univ.filter fun j : Fin r ↦ j.val < k).card = min k r := by
  have hbij : (Finset.univ.filter fun j : Fin r ↦ j.val < k) =
      Finset.univ.map (Fin.castLEEmb (min_le_right k r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, lt_min hj j.isLt⟩, rfl⟩,
      fun ⟨l, hl⟩ ↦ hl ▸ lt_of_lt_of_le l.isLt (min_le_left k r)⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma majorizedBy_of_doublyStochastic {r : ℕ} (M : Fin r → Fin r → ℝ)
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1)
    {y : Fin r → ℝ} (hy : Antitone y) :
    TauCeti.MajorizedBy (fun i ↦ ∑ j, M i j * y j) y := by
  classical
  let u : Fin r → ℝ := fun i ↦ ∑ j, M i j * y j
  have hsum : ∑ i, u i = ∑ j, y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j, one_mul]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort y)]
  set m := min k r
  have hcard_lt : (Finset.univ.filter fun j : Fin r ↦ j.val < m).card = m := by
    rw [card_filter_lt_eq_min, min_eq_left (min_le_right k r)]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  · let S : Finset (Fin r) :=
      (Finset.univ.filter fun i : Fin r ↦ i.val < m).map (Tuple.sortDesc u).toEmbedding
    have hScard : S.card = m := by rw [Finset.card_map, hcard_lt]
    have hpref_u : TauCeti.prefixSum m (TauCeti.decSort u) = ∑ i ∈ S, u i := by
      rw [TauCeti.prefixSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    rw [hpref_u, TauCeti.decSort_eq_self_of_antitone hy]
    let c : Fin r → ℝ := fun j ↦ ∑ i ∈ S, M i j
    have hc_le : ∀ j, c j ≤ 1 := fun j ↦
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hnn i j).trans_eq (hcol j)
    have hc_sum : ∑ j, c j = (m : ℝ) := by
      rw [Finset.sum_comm]
      simpa [hScard] using Finset.sum_congr rfl fun i (_ : i ∈ S) ↦ hrow i
    have hcu : ∑ i ∈ S, u i = ∑ j, c j * y j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    have hm_le : m ≤ r := min_le_right k r
    let t : ℝ := y ⟨m - 1, by omega⟩
    have hsum_le : ∑ j : Fin r, c j * (y j - t) ≤
        ∑ j : Fin r, if j.val < m then y j - t else 0 := Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hj
      · have hyt : 0 ≤ y j - t := sub_nonneg.mpr (hy (Fin.le_def.mpr (by dsimp only; omega)))
        nlinarith [hc_le j]
      · have hyt : y j - t ≤ 0 := sub_nonpos.mpr (hy (Fin.le_def.mpr (by dsimp only; omega)))
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦ hnn i j]
    have hlhs : ∑ j : Fin r, c j * (y j - t) = (∑ i ∈ S, u i) - t * (m : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [← hcu, hc_sum, mul_comm]
    have hrhs : (∑ j : Fin r, if j.val < m then y j - t else 0) =
        TauCeti.prefixSum m y - t * (m : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_sub_distrib, TauCeti.prefixSum_def, Finset.sum_const,
        hcard_lt, nsmul_eq_mul, mul_comm]
    linarith

/-- **Diagonal majorization (Gowda, Paper Prop. 13)**: for every `x : J` and every Jordan frame
`F : JordanFrame J (jordanRank J)`, the diagonal vector `diag x F` is majorized by `eigvals x`. -/
theorem diag_majorizedBy_eigvals (x : J) (F : JordanFrame J (jordanRank J)) :
    TauCeti.MajorizedBy (diag x F).ofLp (eigvals x).ofLp := by
  let G := (frames_nonempty x).choose
  let M : Fin (jordanRank J) → Fin (jordanRank J) → ℝ := fun i j ↦ ⟪F.idem i, G.idem j⟫_ℝ
  have hnn : ∀ i j, 0 ≤ M i j := fun i j ↦
    inner_nonneg_of_isIdempotentElem (F.idem_isIdempotent i) (G.idem_isIdempotent j)
  have hrow : ∀ i, ∑ j, M i j = 1 := fun i ↦ by
    calc ∑ j, ⟪F.idem i, G.idem j⟫_ℝ
        = ⟪F.idem i, 1⟫_ℝ := by rw [← inner_sum Finset.univ G.idem (F.idem i), G.sum_eq_one]
      _ = 1 := by
          rw [real_inner_comm, ← norm_sq_of_isIdempotentElem (F.idem_isIdempotent i),
            norm_eq_one_of_isPrimitiveIdempotent (F.isPrimitive i), one_pow]
  have hcol : ∀ j, ∑ i, M i j = 1 := fun j ↦ by
    calc ∑ i, ⟪F.idem i, G.idem j⟫_ℝ
        = ⟪1, G.idem j⟫_ℝ := by rw [← sum_inner Finset.univ F.idem (G.idem j), F.sum_eq_one]
      _ = 1 := by
          rw [← norm_sq_of_isIdempotentElem (G.idem_isIdempotent j),
            norm_eq_one_of_isPrimitiveIdempotent (G.isPrimitive j), one_pow]
  have hdiag : (diag x F).ofLp = fun i ↦ ∑ j, M i j * (eigvals x).ofLp j := by
    ext i; rw [diag_apply]
    conv_lhs => rw [(frames_nonempty x).choose_spec.1, Diag_def, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_comm, eigvals_def, mul_comm]
  rw [hdiag]; exact majorizedBy_of_doublyStochastic M hnn hrow hcol (eigvals_antitone x)

/-- **Permutation-orbit convex-hull form of diagonal majorization (Paper Prop. 13)**:
`diag x F` lies in the convex hull of the coordinate permutations of `eigvals x`. -/
theorem diag_mem_convexHull_perm_eigvals (x : J) (F : JordanFrame J (jordanRank J)) :
    diag x F ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm (Fin (jordanRank J)) ↦
        WithLp.toLp 2 ((eigvals x).ofLp ∘ σ)) :=
  VariationalAnalysis.majorizedBy_iff_mem_convexHull_perm_euclideanSpace.mp
    (diag_majorizedBy_eigvals x F)

private lemma sum_mul_le_of_majorizedBy {r : ℕ} {a u y : Fin r → ℝ}
    (ha : Antitone a) (hy : Antitone y) (huy : TauCeti.MajorizedBy u y) :
    ∑ i, a i * u i ≤ ∑ i, a i * y i := by
  let P : ℕ → ℝ := fun k ↦ TauCeti.prefixSum k y - TauCeti.prefixSum k u
  have hP_nn : ∀ k : ℕ, 0 ≤ P k := fun k ↦ by
    have h1 : TauCeti.prefixSum k u ≤ TauCeti.prefixSum (min k r) (TauCeti.decSort u) := by
      rw [TauCeti.prefixSum_def, ← card_filter_lt_eq_min (r := r) k]
      exact TauCeti.sum_le_prefixSum_decSort u _
    have h2 : TauCeti.prefixSum (min k r) (TauCeti.decSort u) ≤ TauCeti.prefixSum k y := by
      rw [← TauCeti.decSort_eq_self_of_antitone hy, ← TauCeti.prefixSum_min k (TauCeti.decSort y)]
      exact TauCeti.weaklySubmajorizedBy_def.mp huy.weaklySubmajorizedBy (min k r)
    exact sub_nonneg.mpr (h1.trans h2)
  have habel : ∀ m : ℕ, (hm : m ≤ r) →
      (if h0 : 0 < m then a ⟨m - 1, by omega⟩ * P m else 0) ≤
        ∑ i : Fin r with i.val < m, a i * (y i - u i) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      have hsplit : ∑ i : Fin r with i.val < m + 1, a i * (y i - u i) =
          (∑ i : Fin r with i.val < m, a i * (y i - u i)) +
            a ⟨m, hm_lt⟩ * (y ⟨m, hm_lt⟩ - u ⟨m, hm_lt⟩) := by
        have hfilt : (Finset.univ.filter fun i : Fin r ↦ i.val < m + 1) =
            insert (⟨m, hm_lt⟩ : Fin r) (Finset.univ.filter fun i : Fin r ↦ i.val < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
      have hP_succ : P (m + 1) = P m + (y ⟨m, hm_lt⟩ - u ⟨m, hm_lt⟩) := by
        simp only [P, TauCeti.prefixSum_succ hm_lt]; ring
      rw [hsplit]
      simp only [Nat.succ_pos, ↓reduceDIte]
      have hih := ih (Nat.le_of_succ_le hm)
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp only [P, TauCeti.prefixSum_zero, sub_self, zero_add] at hP_succ ⊢; simp [hP_succ]
      · simp only [hmpos, ↓reduceDIte] at hih
        have hstep : a ⟨m, hm_lt⟩ * P m ≤ a ⟨m - 1, by omega⟩ * P m :=
          mul_le_mul_of_nonneg_right (ha (Fin.le_def.mpr (by dsimp only; omega))) (hP_nn m)
        change a ⟨m, hm_lt⟩ * P (m + 1) ≤ _
        rw [hP_succ, mul_add]; linarith
  have hPr : P r = 0 := by simp only [P, TauCeti.prefixSum_of_le le_rfl, huy.sum_eq, sub_self]
  have hmain := habel r le_rfl
  have hfilt_all : (Finset.univ.filter fun i : Fin r ↦ i.val < r) = Finset.univ := by ext i; simp
  simp only [hfilt_all, hPr, mul_zero, dite_eq_ite, ite_self] at hmain
  have hsub : ∑ i : Fin r, a i * (y i - u i) = (∑ i, a i * y i) - ∑ i, a i * u i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Fan–Theobald–von Neumann inequality**: for all `x, y : J`,
`⟪x, y⟫_ℝ ≤ ⟪eigvals x, eigvals y⟫_ℝ`. -/
theorem inner_le_inner_eigvals (x y : J) : ⟪x, y⟫_ℝ ≤ ⟪eigvals x, eigvals y⟫_ℝ := by
  let F := (frames_nonempty x).choose
  have hxy : ⟪x, y⟫_ℝ = ⟪eigvals x, diag y F⟫_ℝ := by
    conv_lhs => rw [(frames_nonempty x).choose_spec.1]
    rw [real_inner_comm, inner_Diag_eq_inner_diag, real_inner_comm, eigvals_def]
  rw [hxy, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  simpa only [mul_comm] using
    sum_mul_le_of_majorizedBy (eigvals_antitone x) (eigvals_antitone y)
      (diag_majorizedBy_eigvals y F)

/-- **`1`-Lipschitzness of `eigvals` (Baes Cor. 24 / Paper Lemma 4(i))**:
`‖eigvals x - eigvals y‖ ≤ ‖x - y‖` for all `x, y : J`. -/
theorem norm_eigvals_sub_le (x y : J) : ‖eigvals x - eigvals y‖ ≤ ‖x - y‖ := by
  have hsq : ‖eigvals x - eigvals y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_eigvals, norm_eigvals]
    linarith [inner_le_inner_eigvals x y]
  nlinarith [norm_nonneg (eigvals x - eigvals y), norm_nonneg (x - y)]

/-- The ordered eigenvalue map `eigvals` is `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_one_eigvals : LipschitzWith 1 (eigvals (J := J)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]; exact norm_eigvals_sub_le x y

end MajorizationAndLipschitz

/-! ### 3. Spectral blocks, directional derivatives, Bouligand remainder, and block majorization -/

section SpectralBlocksAndDirDeriv

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- The block of indices whose eigenvalue of `x` coincides with `(eigvals x).ofLp p`. -/
noncomputable def eigvalBlock (x : J) (p : Fin (jordanRank J)) : Finset (Fin (jordanRank J)) :=
  Finset.univ.filter fun i ↦ (eigvals x).ofLp i = (eigvals x).ofLp p

theorem eigvalBlock_def (x : J) (p : Fin (jordanRank J)) :
    eigvalBlock x p = Finset.univ.filter fun i ↦ (eigvals x).ofLp i = (eigvals x).ofLp p := rfl

@[simp, grind =]
theorem mem_eigvalBlock_iff {x : J} {p i : Fin (jordanRank J)} :
    i ∈ eigvalBlock x p ↔ (eigvals x).ofLp i = (eigvals x).ofLp p := by simp [eigvalBlock_def]

theorem mem_eigvalBlock_self (x : J) (p : Fin (jordanRank J)) : p ∈ eigvalBlock x p := by simp

/-- The 0-indexed relative position of `p` inside its equal-eigenvalue block `eigvalBlock x p`
(in 1-indexed notation, `l_p(x) = relIndex x p + 1`). -/
noncomputable def relIndex (x : J) (p : Fin (jordanRank J)) : ℕ :=
  (Finset.univ.filter fun i ↦ i < p ∧ (eigvals x).ofLp i = (eigvals x).ofLp p).card

theorem relIndex_def (x : J) (p : Fin (jordanRank J)) :
    relIndex x p =
      (Finset.univ.filter fun i ↦ i < p ∧ (eigvals x).ofLp i = (eigvals x).ofLp p).card := rfl

/-- `relIndex x p` is strictly less than the multiplicity `(eigvalBlock x p).card`. -/
theorem relIndex_lt_card (x : J) (p : Fin (jordanRank J)) :
    relIndex x p < (eigvalBlock x p).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
  · exact mem_eigvalBlock_iff.mpr (Finset.mem_filter.mp hi).2.2
  · have hp : p ∈ Finset.univ.filter
        (fun i ↦ i < p ∧ (eigvals x).ofLp i = (eigvals x).ofLp p) :=
      heq.symm ▸ mem_eigvalBlock_self x p
    exact lt_irrefl p (Finset.mem_filter.mp hp).2.1

private lemma relIndex_lt_of_lt_of_eigvals_eq {x : J} {p q : Fin (jordanRank J)}
    (hpq : p < q) (heq : (eigvals x).ofLp p = (eigvals x).ofLp q) :
    relIndex x p < relIndex x q := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun hEq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans hpq, hi.2.trans heq⟩
  · have hp : p ∈ Finset.univ.filter
        (fun i ↦ i < q ∧ (eigvals x).ofLp i = (eigvals x).ofLp q) := by simp [hpq, heq]
    rw [← hEq] at hp; exact lt_irrefl p (Finset.mem_filter.mp hp).2.1

private noncomputable def relIndexEquiv (x : J) (p : Fin (jordanRank J)) :
    Fin (eigvalBlock x p).card ≃ {i : Fin (jordanRank J) // i ∈ eigvalBlock x p} := by
  let f : {i : Fin (jordanRank J) // i ∈ eigvalBlock x p} → Fin (eigvalBlock x p).card :=
    fun i ↦ ⟨relIndex x i.val, by
      have hBi : eigvalBlock x i.val = eigvalBlock x p := by
        simp only [eigvalBlock_def, mem_eigvalBlock_iff.mp i.property]
      have hlt := relIndex_lt_card x i.val; rwa [hBi] at hlt⟩
  have hfinj : Function.Injective f := fun i₁ i₂ hfi ↦ by
    have heq : (eigvals x).ofLp i₁.val = (eigvals x).ofLp i₂.val :=
      (mem_eigvalBlock_iff.mp i₁.property).trans (mem_eigvalBlock_iff.mp i₂.property).symm
    have hreq : relIndex x i₁.val = relIndex x i₂.val := congrArg Fin.val hfi
    rcases lt_trichotomy i₁.val i₂.val with hlt | h | hgt
    · exact absurd hreq (ne_of_lt (relIndex_lt_of_lt_of_eigvals_eq hlt heq))
    · exact Subtype.ext h
    · exact absurd hreq (ne_of_gt (relIndex_lt_of_lt_of_eigvals_eq hgt heq.symm))
  have hcard : Fintype.card {i : Fin (jordanRank J) // i ∈ eigvalBlock x p} =
      Fintype.card (Fin (eigvalBlock x p).card) := by
    rw [Fintype.card_coe, Fintype.card_fin]
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)).symm

private lemma relIndex_relIndexEquiv (x : J) (p : Fin (jordanRank J))
    (k : Fin (eigvalBlock x p).card) :
    relIndex x (relIndexEquiv x p k).val = k.val :=
  congrArg Fin.val ((relIndexEquiv x p).symm.apply_symm_apply k)

private lemma relIndexEquiv_symm_val (x : J) (p : Fin (jordanRank J))
    (i : {i : Fin (jordanRank J) // i ∈ eigvalBlock x p}) :
    ((relIndexEquiv x p).symm i).val = relIndex x i.val := rfl

/-- The **spectral idempotent** `e_p(x)` attached to the eigenvalue `(eigvals x).ofLp p`, defined
as the sum of the primitive frame idempotents with eigenvalue `(eigvals x).ofLp p`. -/
noncomputable def spectralIdem (x : J) (p : Fin (jordanRank J)) : J :=
  ∑ i ∈ eigvalBlock x p, (frames_nonempty x).choose.idem i

theorem spectralIdem_def (x : J) (p : Fin (jordanRank J)) :
    spectralIdem x p = ∑ i ∈ eigvalBlock x p, (frames_nonempty x).choose.idem i := rfl

/-- Frame independence of `spectralIdem`: for every `F ∈ frames x`,
`spectralIdem x p = ∑ i ∈ eigvalBlock x p, F.idem i`. -/
theorem spectralIdem_eq_sum_of_mem_frames {x : J} {F : JordanFrame J (jordanRank J)}
    (hF : F ∈ frames x) (p : Fin (jordanRank J)) :
    spectralIdem x p = ∑ i ∈ eigvalBlock x p, F.idem i := by
  let G := (frames_nonempty x).choose
  have hdiagF : diag x F = eigvals x := (eigvals_eq_diag_of_mem_frames hF).symm
  have hsum := spectral_idempotent_sum_eq
    G.idem_isIdempotent G.orthogonal G.sum_eq_one (frames_nonempty x).choose_spec.1.symm
    F.idem_isIdempotent F.orthogonal F.sum_eq_one hF.1.symm ((eigvals x).ofLp p)
  have h1 : spectralIdem x p =
      ∑ i with (diag x G).ofLp i = (eigvals x).ofLp p, G.idem i := by
    rw [spectralIdem_def, eigvalBlock_def]
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  have h2 : (∑ i with (diag x F).ofLp i = (eigvals x).ofLp p, F.idem i) =
      ∑ i ∈ eigvalBlock x p, F.idem i := by
    rw [eigvalBlock_def]
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_filter, hdiagF]
  exact h1.trans (hsum.trans h2)

/-- Each spectral idempotent `spectralIdem x p` is an idempotent element of `J`. -/
theorem spectralIdem_isIdempotent (x : J) (p : Fin (jordanRank J)) :
    IsIdempotentElem (spectralIdem x p) :=
  isIdempotentElem_sum_orthogonal (fun i _ ↦ (frames_nonempty x).choose.idem_isIdempotent i)
    (fun _ _ _ _ hij ↦ (frames_nonempty x).choose.orthogonal hij)

/-- Equal eigenvalues share the same spectral idempotent. -/
theorem spectralIdem_eq_of_eigvals_eq {x : J} {p q : Fin (jordanRank J)}
    (h : (eigvals x).ofLp p = (eigvals x).ofLp q) :
    spectralIdem x p = spectralIdem x q := by
  simp only [spectralIdem_def, eigvalBlock_def, h]

/-- Spectral idempotents attached to distinct eigenvalues are orthogonal. -/
theorem spectralIdem_mul_eq_zero_of_ne {x : J} {p q : Fin (jordanRank J)}
    (h : (eigvals x).ofLp p ≠ (eigvals x).ofLp q) :
    spectralIdem x p * spectralIdem x q = 0 := by
  rw [spectralIdem_def, spectralIdem_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj ↦ (frames_nonempty x).choose.orthogonal fun hij ↦
    h ((mem_eigvalBlock_iff.mp hi).symm.trans (hij ▸ mem_eigvalBlock_iff.mp hj))

private noncomputable def spectralBlockFrame {x : J} {F : JordanFrame J (jordanRank J)}
    (hF : F ∈ frames x) (p : Fin (jordanRank J))
    (eB : Fin (eigvalBlock x p).card ≃ {i : Fin (jordanRank J) // i ∈ eigvalBlock x p}) :
    JordanFrame (PeirceOne (spectralIdem_isIdempotent x p)) (eigvalBlock x p).card := by
  have hmem : ∀ i ∈ eigvalBlock x p, F.idem i ∈ peirceOne ℝ (spectralIdem x p) := fun i hi ↦ by
    rw [mem_peirceOne_iff, spectralIdem_eq_sum_of_mem_frames hF p, Finset.sum_mul,
      Finset.sum_eq_single i]
    · exact (F.idem_isIdempotent i).eq
    · intro j _ hji; exact F.orthogonal hji
    · intro hi'; exact (hi' hi).elim
  refine
    { idem := fun k ↦ ⟨F.idem (eB k).val, hmem (eB k).val (eB k).property⟩
      isPrimitive := fun k ↦
        isPrimitiveIdempotent_peirceOne_of_mem (F.isPrimitive (eB k).val) (hmem (eB k).val
            (eB k).property)
      orthogonal := fun k₁ k₂ hne ↦
        PeirceOne.ext (F.orthogonal fun h ↦ hne (eB.injective (Subtype.ext h)))
      sum_eq_one := PeirceOne.ext (by
        rw [peirceOne_sum_val, PeirceOne.one_val]
        exact ((Equiv.sum_comp eB fun s ↦ F.idem s.val).trans
          (Finset.sum_coe_sort (eigvalBlock x p) F.idem)).trans
          (spectralIdem_eq_sum_of_mem_frames hF p).symm) }

/-- The Jordan rank of the Peirce `1`-subalgebra `PeirceOne (spectralIdem_isIdempotent x p)` equals
the multiplicity `(eigvalBlock x p).card` of the eigenvalue `(eigvals x).ofLp p`. -/
theorem jordanRank_peirceOne_spectralIdem (x : J) (p : Fin (jordanRank J)) :
    jordanRank (PeirceOne (spectralIdem_isIdempotent x p)) = (eigvalBlock x p).card :=
  (jordanFrame_card_eq_rank
    (spectralBlockFrame (frames_nonempty x).choose_spec p (relIndexEquiv x p))).symm

/-- The directional derivative vector `λ'(x; z)` of the ordered eigenvalue map `eigvals` at `x`
along `z`, given by Baes's formula `(eigvalsDirDeriv x z)_p = λ_{relIndex x p}(Q_{e_p(x)} z,
V(e_p(x), 1))`. -/
noncomputable def eigvalsDirDeriv (x z : J) : EuclideanSpace ℝ (Fin (jordanRank J)) :=
  WithLp.toLp 2 fun p ↦
    (eigvals (quadOpPeirceOne (spectralIdem_isIdempotent x p) z)).ofLp
      ⟨relIndex x p, by rw [jordanRank_peirceOne_spectralIdem]; exact relIndex_lt_card x p⟩

@[simp]
theorem eigvalsDirDeriv_apply (x z : J) (p : Fin (jordanRank J)) :
    (eigvalsDirDeriv x z).ofLp p =
      (eigvals (quadOpPeirceOne (spectralIdem_isIdempotent x p) z)).ofLp
        ⟨relIndex x p, by rw [jordanRank_peirceOne_spectralIdem]; exact relIndex_lt_card x p⟩ :=
  rfl

/-- Positive homogeneity of `eigvalsDirDeriv x` in the direction argument `z`. -/
theorem eigvalsDirDeriv_smul_nonneg (x z : J) {a : ℝ} (ha : 0 ≤ a) :
    eigvalsDirDeriv x (a • z) = a • eigvalsDirDeriv x z := by
  ext p
  simp only [eigvalsDirDeriv_apply, quadOpPeirceOne_smul, eigvals_smul_nonneg ha,
    PiLp.smul_apply, smul_eq_mul]

/-- Every coordinate of `eigvalsDirDeriv x z` has absolute value at most `‖z‖`. -/
theorem norm_eigvalsDirDeriv_apply_le (x z : J) (p : Fin (jordanRank J)) :
    |(eigvalsDirDeriv x z).ofLp p| ≤ ‖z‖ := by
  rw [eigvalsDirDeriv_apply]
  let w := quadOpPeirceOne (spectralIdem_isIdempotent x p) z
  let k : Fin (jordanRank (PeirceOne (spectralIdem_isIdempotent x p))) :=
    ⟨relIndex x p, by rw [jordanRank_peirceOne_spectralIdem]; exact relIndex_lt_card x p⟩
  calc |(eigvals w).ofLp k| = ‖(eigvals w).ofLp k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖eigvals w‖ := PiLp.norm_apply_le (eigvals w) k
    _ = ‖w‖ := norm_eigvals w
    _ ≤ ‖z‖ := norm_quadOpPeirceOne_le _ z

private lemma eigvals_quadOpPeirceOne_congr {c₁ c₂ : J} (hc₁ : IsIdempotentElem c₁)
    (hc₂ : IsIdempotentElem c₂) (h : c₁ = c₂) (z : J)
    (k₁ : Fin (jordanRank (PeirceOne hc₁))) (k₂ : Fin (jordanRank (PeirceOne hc₂)))
    (hk : k₁.val = k₂.val) :
    (eigvals (quadOpPeirceOne hc₁ z)).ofLp k₁ = (eigvals (quadOpPeirceOne hc₂ z)).ofLp k₂ := by
  subst h; rw [Fin.ext hk]

end SpectralBlocksAndDirDeriv

/-! #### Inner-derivation exponential automorphism and quadratic perturbation bound -/

section DerivationExponential

variable {J : Type*} [EuclideanJordanAlgebra J]

private lemma mul_mul_mem_peirceHalf_of_orthogonal {e₁ e₂ : J}
    (he₁ : IsIdempotentElem e₁) (horth : e₁ * e₂ = 0) (z : J) :
    e₁ * (e₂ * z) ∈ peirceHalf ℝ e₁ := by
  have hcomm := commute_mulLeft_of_isIdempotentElem_mul_eq_zero he₁ horth
  have hcomm_apply : ∀ u : J, e₁ * (e₂ * u) = e₂ * (e₁ * u) := fun u ↦ by
    simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      DFunLike.congr_fun hcomm.eq u
  set z₁ := peirceProjOne ℝ e₁ z; set z₂ := peirceProjHalf ℝ e₁ z; set z₀ := peirceProjZero ℝ e₁ z
  have he2_0 : e₂ ∈ peirceZero ℝ e₁ := (mem_peirceZero_iff ℝ).mpr horth
  have h1 : e₂ * z₁ = 0 := mul_comm z₁ e₂ ▸
    mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ he₁ (peirceProjOne_mem_peirceOne ℝ he₁ z) he2_0
  have h0 : e₁ * (e₂ * z₀) = 0 := (mem_peirceZero_iff ℝ).mp
    (mul_mem_peirceZero ℝ he₁ he2_0 (peirceProjZero_mem_peirceZero ℝ he₁ z))
  have h2_mem : e₂ * z₂ ∈ peirceHalf ℝ e₁ := by
    rw [mem_peirceHalf_iff, hcomm_apply,
      (mem_peirceHalf_iff ℝ).mp (peirceProjHalf_mem_peirceHalf ℝ he₁ z), mul_smul_comm]
  have hEq : e₁ * (e₂ * z) = (1 / 2 : ℝ) • (e₂ * z₂) := by
    conv_lhs => rw [eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e₁ z]
    rw [mul_add, mul_add, mul_add, mul_add, h1, mul_zero, zero_add, h0, add_zero,
      (mem_peirceHalf_iff ℝ).mp h2_mem, invOf_eq_inv, one_div]
  rw [hEq]; exact Submodule.smul_mem _ _ h2_mem

variable [FiniteDimensional ℝ J]

private noncomputable def mulCLM (K : Type*) [EuclideanJordanAlgebra K] [FiniteDimensional ℝ K] :
    K →L[ℝ] K →L[ℝ] K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (LinearMap.mulLeft ℝ a).toContinuousLinearMap
      map_add' := fun a b ↦ by ext u; exact add_mul a b u
      map_smul' := fun r a ↦ by ext u; exact smul_mul_assoc r a u }

private lemma mulCLM_apply (a b : J) : mulCLM J a b = a * b := rfl

private lemma exp_mul_exp_neg (δ : J →L[ℝ] J) :
    (NormedSpace.exp δ : J →L[ℝ] J) * NormedSpace.exp (-δ) = 1 := by
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.neg_right (Commute.refl δ))
    ((NormedSpace.expSeries_radius_eq_top ℝ (J →L[ℝ] J)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (J →L[ℝ] J)).symm ▸ edist_lt_top _ _),
    add_neg_cancel, NormedSpace.exp_zero]

private lemma exp_derivation_isJordanAut (δ : J →L[ℝ] J)
    (hderiv : ∀ a b : J, δ (a * b) = δ a * b + a * δ b) :
    (NormedSpace.exp δ : J →L[ℝ] J) (1 : J) = 1 ∧
      ∀ a b : J, (NormedSpace.exp δ : J →L[ℝ] J) (a * b) =
        (NormedSpace.exp δ : J →L[ℝ] J) a * (NormedSpace.exp δ : J →L[ℝ] J) b := by
  have hδ1 : δ (1 : J) = 0 := by
    have h := hderiv 1 1; rw [one_mul, mul_one, one_mul] at h; exact left_eq_add.mp h
  have h1 : (NormedSpace.exp δ : J →L[ℝ] J) (1 : J) = 1 := by
    let f : ℝ → J := fun t ↦ (NormedSpace.exp (t • δ) : J →L[ℝ] J) 1
    have hf : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
      have hE := (hasDerivAt_exp_smul_const δ t).clm_apply (hasDerivAt_const t (1 : J))
      simpa only [f, mul_apply_eq_comp, hδ1, map_zero, add_zero] using hE
    have hconst : f 1 = f 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv) 1 0
    simpa [f, NormedSpace.exp_zero] using hconst
  have hmul : ∀ a b : J,
      (NormedSpace.exp δ : J →L[ℝ] J) (a * b) =
        (NormedSpace.exp δ : J →L[ℝ] J) a * (NormedSpace.exp δ : J →L[ℝ] J) b := fun a b ↦ by
    let fa : ℝ → J := fun t ↦ (NormedSpace.exp (t • δ) : J →L[ℝ] J) a
    let fb : ℝ → J := fun t ↦ (NormedSpace.exp (t • δ) : J →L[ℝ] J) b
    let g : ℝ → J := fun t ↦ (NormedSpace.exp (t • (-δ)) : J →L[ℝ] J) (fa t * fb t)
    have hfa : ∀ t : ℝ, HasDerivAt fa (δ (fa t)) t := fun t ↦ by
      have hE := (hasDerivAt_exp_smul_const' δ t).clm_apply (hasDerivAt_const t a)
      simpa only [fa, mul_apply_eq_comp, map_zero, add_zero] using hE
    have hfb : ∀ t : ℝ, HasDerivAt fb (δ (fb t)) t := fun t ↦ by
      have hE := (hasDerivAt_exp_smul_const' δ t).clm_apply (hasDerivAt_const t b)
      simpa only [fb, mul_apply_eq_comp, map_zero, add_zero] using hE
    have hprod : ∀ t : ℝ, HasDerivAt (fun s ↦ fa s * fb s) (δ (fa t * fb t)) t := fun t ↦ by
      have hP := ((mulCLM J).hasFDerivAt.comp_hasDerivAt t (hfa t)).clm_apply (hfb t)
      simpa only [Function.comp_apply, mulCLM_apply, ← hderiv (fa t) (fb t)] using hP
    have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hE := (hasDerivAt_exp_smul_const (-δ) t).clm_apply (hprod t)
      have hcancel : ((NormedSpace.exp (t • (-δ)) : J →L[ℝ] J) * (-δ)) (fa t * fb t) +
          (NormedSpace.exp (t • (-δ)) : J →L[ℝ] J) (δ (fa t * fb t)) = 0 := by
        simp only [mul_apply_eq_comp, neg_apply, map_neg, neg_add_cancel]
      simpa only [g, hcancel] using hE
    have hconst : g 1 = g 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) 1 0
    have h10 : (NormedSpace.exp (-δ) : J →L[ℝ] J)
        ((NormedSpace.exp δ : J →L[ℝ] J) a * (NormedSpace.exp δ : J →L[ℝ] J) b) = a * b := by
      simpa [g, fa, fb, NormedSpace.exp_zero] using hconst
    calc (NormedSpace.exp δ : J →L[ℝ] J) (a * b)
        = ((NormedSpace.exp δ : J →L[ℝ] J) * NormedSpace.exp (-δ))
            ((NormedSpace.exp δ : J →L[ℝ] J) a * (NormedSpace.exp δ : J →L[ℝ] J) b) := by
            rw [mul_apply_eq_comp, h10]
      _ = (NormedSpace.exp δ : J →L[ℝ] J) a * (NormedSpace.exp δ : J →L[ℝ] J) b := by
            rw [exp_mul_exp_neg]; rfl
  exact ⟨h1, hmul⟩

private lemma norm_exp_sub_one_sub_le (T : J →L[ℝ] J) :
    ‖(NormedSpace.exp T : J →L[ℝ] J) - 1 - T‖ ≤ ‖T‖ ^ 2 * Real.exp ‖T‖ := by
  have hsum_norm : Summable fun n : ℕ ↦ ‖((n.factorial : ℝ)⁻¹) • T ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial ‖T‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' T hn
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • T ^ n := hsum_norm.of_norm
  have htail : (NormedSpace.exp T : J →L[ℝ] J) - 1 - T =
      ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • T ^ (k + 2) := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) T, hsum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, zero_add,
      Nat.factorial_one, pow_one]
    abel
  have hsum_tail : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹) • T ^ (k + 2)‖ :=
    (summable_nat_add_iff 2).mpr hsum_norm
  rw [htail]
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • T ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • T ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsum_tail
    _ ≤ ∑' k : ℕ, ‖T‖ ^ 2 * (‖T‖ ^ k / (k.factorial : ℝ)) := by
        refine hsum_tail.tsum_le_tsum (fun k ↦ ?_)
          ((Real.summable_pow_div_factorial ‖T‖).mul_left (‖T‖ ^ 2))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          inv_mul_eq_div]
        have hpow : ‖T ^ (k + 2)‖ ≤ ‖T‖ ^ 2 * ‖T‖ ^ k :=
          (norm_pow_le' T (by omega)).trans_eq (by rw [pow_add, mul_comm])
        have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
        calc ‖T ^ (k + 2)‖ / ((k + 2).factorial : ℝ)
            ≤ (‖T‖ ^ 2 * ‖T‖ ^ k) / ((k + 2).factorial : ℝ) :=
              div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
          _ ≤ (‖T‖ ^ 2 * ‖T‖ ^ k) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_left (by positivity)
                (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
          _ = ‖T‖ ^ 2 * (‖T‖ ^ k / (k.factorial : ℝ)) := mul_div_assoc _ _ _
    _ = ‖T‖ ^ 2 * Real.exp ‖T‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exists_derivation_cancel_offDiag {S : Finset ℝ} {e : ℝ → J}
    (he : ∀ α ∈ S, IsIdempotentElem (e α))
    (horth : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → e α * e β = 0)
    (hsum : ∑ α ∈ S, e α = 1) (x : J) (hx : ∑ α ∈ S, α • e α = x) :
    ∃ D : J →L[ℝ] J →L[ℝ] J,
      (∀ z a b : J, D z (a * b) = D z a * b + a * D z b) ∧
      (∀ z : J, D z x = z - ∑ α ∈ S, quadOp ℝ (e α) z) := by
  classical
  let termEnd : ℝ → ℝ → J → Module.End ℝ J := fun α β z ↦
    (8 / (α - β)) • (TauCeti.jordanInnerDerivation ℝ (e α * (e β * z)) (e α) : Module.End ℝ J)
  let termLin : ℝ → ℝ → J →ₗ[ℝ] J →L[ℝ] J := fun α β ↦
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap (termEnd α β z)
      map_add' := fun z₁ z₂ ↦ by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', termEnd, LinearMap.smul_apply,
          TauCeti.jordanInnerDerivation_apply, add_apply, mul_add, add_mul, smul_add, smul_sub]
        abel
      map_smul' := fun r z ↦ by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', termEnd, LinearMap.smul_apply,
          TauCeti.jordanInnerDerivation_apply, smul_apply, RingHom.id_apply, mul_smul_comm,
          smul_mul_assoc, smul_sub]
        simp_rw [smul_comm r] }
  let D : J →L[ℝ] J →L[ℝ] J :=
    LinearMap.toContinuousLinearMap (∑ α ∈ S, ∑ β ∈ S.filter (· ≠ α), termLin α β)
  refine ⟨D, fun z a b ↦ ?_, fun z ↦ ?_⟩
  · have hterm_deriv : ∀ α β : ℝ,
        termLin α β z (a * b) = termLin α β z a * b + a * termLin α β z b := fun α β ↦ by
      change (8 / (α - β)) • (TauCeti.jordanInnerDerivation ℝ (e α * (e β * z)) (e α) :
          Module.End ℝ J) (a * b) = _
      rw [TauCeti.derivationLieAlgebra.leibniz, smul_add, ← smul_mul_assoc, ← mul_smul_comm]; rfl
    simp only [D, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm_deriv α β
  · have hterm_x : ∀ α ∈ S, ∀ β ∈ S.filter (· ≠ α),
        (8 / (α - β)) • ((e α * (e β * z)) * (e α * x) - e α * ((e α * (e β * z)) * x)) =
          (2 : ℝ) • (e α * (e β * z)) := fun α hα β hβ ↦ by
      have hβS : β ∈ S := (Finset.mem_filter.mp hβ).1
      have hβα : β ≠ α := (Finset.mem_filter.mp hβ).2
      have hαβ : α ≠ β := hβα.symm
      set u := e α * (e β * z)
      have huα : u ∈ peirceHalf ℝ (e α) :=
        mul_mul_mem_peirceHalf_of_orthogonal (he α hα) (horth α hα β hβS hαβ) z
      have hcomm : e α * (e β * z) = e β * (e α * z) := by
        have hc := commute_mulLeft_of_isIdempotentElem_mul_eq_zero (he α hα) (horth α hα β hβS hαβ)
        simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using
          DFunLike.congr_fun hc.eq z
      have huβ : u ∈ peirceHalf ℝ (e β) := by
        rw [show u = e β * (e α * z) from hcomm]
        exact mul_mul_mem_peirceHalf_of_orthogonal (he β hβS) (horth β hβS α hα hβα) z
      have heα_u : e α * u = (1 / 2 : ℝ) • u := by
        rw [(mem_peirceHalf_iff ℝ).mp huα, invOf_eq_inv, one_div]
      have heβ_u : e β * u = (1 / 2 : ℝ) • u := by
        rw [(mem_peirceHalf_iff ℝ).mp huβ, invOf_eq_inv, one_div]
      have heγ_u : ∀ γ ∈ S, γ ≠ α → γ ≠ β → e γ * u = 0 := fun γ hγ hγα hγβ ↦ by
        have hab_idem := isIdempotentElem_add_of_mul_eq_zero (he α hα) (he β hβS)
          (horth α hα β hβS hαβ)
        have hu1 : u ∈ peirceOne ℝ (e α + e β) := by
          rw [mem_peirceOne_iff, add_mul, heα_u, heβ_u]; module
        have hγ0 : e γ ∈ peirceZero ℝ (e α + e β) := by
          rw [mem_peirceZero_iff, add_mul, horth α hα γ hγ hγα.symm, horth β hβS γ hγ hγβ.symm,
            add_zero]
        exact mul_comm u (e γ) ▸
          mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hab_idem hu1 hγ0
      have heα_x : e α * x = α • e α := by
        rw [← hx, Finset.mul_sum, Finset.sum_eq_single α]
        · rw [mul_smul_comm, (he α hα).eq]
        · intro γ hγ hγα; rw [mul_smul_comm, horth α hα γ hγ hγα.symm, smul_zero]
        · intro h; exact (h hα).elim
      have hu_x : u * x = ((α + β) / 2 : ℝ) • u := by
        rw [mul_comm, ← hx, Finset.sum_mul]
        have hsub : ({α, β} : Finset ℝ) ⊆ S := by
          intro γ hγ; simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub (fun γ hγ hγnot ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
          rw [smul_mul_assoc, heγ_u γ hγ hγnot.1 hγnot.2, smul_zero])]
        rw [Finset.sum_pair hαβ, smul_mul_assoc, smul_mul_assoc, heα_u, heβ_u]; module
      rw [heα_x, mul_smul_comm, mul_comm u (e α), heα_u, hu_x, mul_smul_comm, heα_u, smul_smul,
        smul_smul, ← sub_smul, smul_smul]
      have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
      congr 1; field_simp; ring
    have hD_x : D z x = (2 : ℝ) • ∑ α ∈ S, ∑ β ∈ S.filter (· ≠ α), e α * (e β * z) := by
      simp only [D, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, FunLike.coe_sum,
        Finset.sum_apply, termLin, LinearMap.coe_mk, AddHom.coe_mk, termEnd, LinearMap.smul_apply,
        TauCeti.jordanInnerDerivation_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ hterm_x α hα β hβ
    have hsplit : ∑ α ∈ S, e α * (e α * z) +
        ∑ α ∈ S, ∑ β ∈ S.filter (· ≠ α), e α * (e β * z) = z := by
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ α ∈ S, e α * (e α * z) + ∑ β ∈ S.filter (· ≠ α), e α * (e β * z) =
          e α * z := fun α hα ↦ by
        have hpart := Finset.sum_filter_add_sum_filter_not S (fun β ↦ β ≠ α)
          (fun β ↦ e α * (e β * z))
        have hsing : S.filter (fun β ↦ ¬ β ≠ α) = {α} := by
          ext β; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ h.symm ▸ ⟨hα, rfl⟩⟩
        rw [hsing, Finset.sum_singleton, add_comm] at hpart
        rw [hpart, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, hsum, one_mul]
    have hdiag : ∑ α ∈ S, quadOp ℝ (e α) z = (2 : ℝ) • (∑ α ∈ S, e α * (e α * z)) - z := by
      have hq : ∀ α ∈ S, quadOp ℝ (e α) z = (2 : ℝ) • (e α * (e α * z)) - e α * z := fun α hα ↦ by
        rw [quadOp_apply, (he α hα).eq, two_smul]
      rw [Finset.sum_congr rfl hq, Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_mul,
        hsum, one_mul]
    have h2 : (2 : ℝ) • (∑ α ∈ S, e α * (e α * z)) +
        (2 : ℝ) • (∑ α ∈ S, ∑ β ∈ S.filter (· ≠ α), e α * (e β * z)) = z + z := by
      rw [← smul_add, hsplit, two_smul]
    rw [hD_x, hdiag]
    calc (2 : ℝ) • ∑ α ∈ S, ∑ β ∈ S.filter (· ≠ α), e α * (e β * z)
        = z + z - (2 : ℝ) • ∑ α ∈ S, e α * (e α * z) := eq_sub_of_add_eq' h2
      _ = z - ((2 : ℝ) • ∑ α ∈ S, e α * (e α * z) - z) := by abel

variable [IsCanonicalTraceInner J]

private lemma eigvals_exp_derivation (δ : J →L[ℝ] J)
    (hderiv : ∀ a b : J, δ (a * b) = δ a * b + a * δ b) (y : J) :
    eigvals ((NormedSpace.exp δ : J →L[ℝ] J) y) = eigvals y := by
  have h12 := exp_derivation_isJordanAut δ hderiv
  let E : J →L[ℝ] J := NormedSpace.exp δ; let Einv : J →L[ℝ] J := NormedSpace.exp (-δ)
  have hl : E * Einv = 1 := exp_mul_exp_neg δ
  have hr : Einv * E = 1 := by simpa [E, Einv] using exp_mul_exp_neg (-δ)
  let Φ : J ≃ₗ[ℝ] J :=
    { toFun := E, invFun := Einv, map_add' := map_add E, map_smul' := map_smul E
      left_inv := fun u ↦ by change (Einv * E) u = u; rw [hr]; rfl
      right_inv := fun u ↦ by change (E * Einv) u = u; rw [hl]; rfl }
  exact eigvals_map_of_jordanAut Φ h12.1 h12.2 y

private lemma spectralBlock_props (x : J) :
    let S : Finset ℝ := Finset.univ.image (eigvals x).ofLp
    let F₀ := (frames_nonempty x).choose
    let e : ℝ → J := fun α ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ (eigvals x).ofLp i = α), F₀.idem i
    (∀ α : ℝ, IsIdempotentElem (e α)) ∧
    (∀ α β : ℝ, α ≠ β → e α * e β = 0) ∧
    (∑ α ∈ S, e α = 1) ∧
    (∑ α ∈ S, α • e α = x) := by
  classical
  let S := Finset.univ.image (eigvals x).ofLp
  let F₀ := (frames_nonempty x).choose
  let e : ℝ → J := fun α ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ (eigvals x).ofLp i = α), F₀.idem i
  refine ⟨fun α ↦ isIdempotentElem_sum_orthogonal (fun i _ ↦ F₀.idem_isIdempotent i)
    (fun _ _ _ _ hij ↦ F₀.orthogonal hij), fun α β hαβ ↦ ?_, ?_, ?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj ↦ F₀.orthogonal fun hij ↦
      hαβ ((Finset.mem_filter.mp hi).2.symm.trans (hij ▸ (Finset.mem_filter.mp hj).2))
  · rw [Finset.sum_fiberwise_of_maps_to (t := S) (g := (eigvals x).ofLp)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)), F₀.sum_eq_one]
  · calc ∑ α ∈ S, α • e α
        = ∑ α ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ (eigvals x).ofLp i = α),
            (eigvals x).ofLp i • F₀.idem i := Finset.sum_congr rfl fun α _ ↦ by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = x := by
          rw [Finset.sum_fiberwise_of_maps_to (t := S) (g := (eigvals x).ofLp)
            (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
          exact (frames_nonempty x).choose_spec.1.symm

private lemma exists_eigvals_add_blockDiag_eq (x : J) :
    let S : Finset ℝ := Finset.univ.image (eigvals x).ofLp
    let F₀ := (frames_nonempty x).choose
    let e : ℝ → J := fun α ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ (eigvals x).ofLp i = α), F₀.idem i
    ∃ δ > 0, ∀ z : J, ‖z‖ < δ →
      eigvals (x + ∑ α ∈ S, quadOp ℝ (e α) z) = eigvals x + eigvalsDirDeriv x z := by
  classical
  let S := Finset.univ.image (eigvals x).ofLp; let F₀ := (frames_nonempty x).choose
  let B : ℝ → Finset (Fin (jordanRank J)) := fun α ↦
    Finset.univ.filter fun i ↦ (eigvals x).ofLp i = α
  let e : ℝ → J := fun α ↦ ∑ i ∈ B α, F₀.idem i
  obtain ⟨he_idem, he_orth, _, hx_sum⟩ := spectralBlock_props x
  have hrank_e : ∀ α ∈ S, jordanRank (PeirceOne (he_idem α)) = (B α).card := by
    intro α hα; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    exact jordanRank_peirceOne_spectralIdem x p
  let diffs := Finset.univ.filter fun pq : Fin (jordanRank J) × Fin (jordanRank J) ↦
    (eigvals x).ofLp pq.2 < (eigvals x).ofLp pq.1
  let δ : ℝ :=
    if hne : diffs.Nonempty then
      (diffs.inf' hne fun pq ↦ (eigvals x).ofLp pq.1 - (eigvals x).ofLp pq.2) / 2
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · have hmin : 0 < diffs.inf' hne fun pq ↦ (eigvals x).ofLp pq.1 - (eigvals x).ofLp pq.2 :=
        (Finset.lt_inf'_iff hne).mpr fun pq hpq ↦ sub_pos.mpr (Finset.mem_filter.mp hpq).2
      linarith
    · norm_num
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  let G : ∀ α : ℝ, JordanFrame (PeirceOne (he_idem α)) (jordanRank (PeirceOne (he_idem α))) :=
    fun α ↦ (frames_nonempty (quadOpPeirceOne (he_idem α) z)).choose
  have hG : ∀ α : ℝ, G α ∈ frames (quadOpPeirceOne (he_idem α) z) :=
    fun α ↦ (frames_nonempty (quadOpPeirceOne (he_idem α) z)).choose_spec
  have hidx_lt : ∀ p : Fin (jordanRank J),
      relIndex x p < jordanRank (PeirceOne (he_idem ((eigvals x).ofLp p))) := fun p ↦ by
    rw [hrank_e _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))]; exact relIndex_lt_card x p
  let idxOf : ∀ p, Fin (jordanRank (PeirceOne (he_idem ((eigvals x).ofLp p)))) :=
    fun p ↦ ⟨relIndex x p, hidx_lt p⟩
  have hbij_block : ∀ α ∈ S, ∀ k : Fin (jordanRank (PeirceOne (he_idem α))),
      ∃! p : Fin (jordanRank J), p ∈ B α ∧ relIndex x p = k.val := by
    intro α hα; obtain ⟨p₀, _, rfl⟩ := Finset.mem_image.mp hα
    let eqv := (finCongr (jordanRank_peirceOne_spectralIdem x p₀)).trans (relIndexEquiv x p₀)
    intro k
    refine ⟨(eqv k).val, ⟨(eqv k).property, relIndex_relIndexEquiv x p₀ _⟩, fun q ⟨hq, hqrel⟩ ↦ ?_⟩
    have hq_symm : eqv.symm ⟨q, hq⟩ = k := Fin.ext (by
      change ((relIndexEquiv x p₀).symm ⟨q, hq⟩).val = k.val; rw [relIndexEquiv_symm_val, hqrel])
    exact congrArg Subtype.val (by rw [← hq_symm, eqv.apply_symm_apply] : (⟨q, hq⟩ : _) = eqv k)
  have hsum_block : ∀ (α : ℝ) (hα : α ∈ S) (f : Fin (jordanRank J) → J)
      (g : Fin (jordanRank (PeirceOne (he_idem α))) → J),
      (∀ p (hp : p ∈ B α), f p = g ⟨relIndex x p, (Finset.mem_filter.mp hp).2 ▸ hidx_lt p⟩) →
      ∑ p ∈ B α, f p = ∑ k, g k := fun α hα f g hfg ↦
    Finset.sum_bij'
      (fun p hp ↦ ⟨relIndex x p, (Finset.mem_filter.mp hp).2 ▸ hidx_lt p⟩)
      (fun k _ ↦ (hbij_block α hα k).choose) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ (hbij_block α hα k).choose_spec.1.1)
      (fun p hp ↦ ((hbij_block α hα _).choose_spec.2 p ⟨hp, rfl⟩).symm)
      (fun k _ ↦ Fin.ext (hbij_block α hα k).choose_spec.1.2) hfg
  let H : JordanFrame J (jordanRank J) :=
    { idem := fun p ↦ ((G ((eigvals x).ofLp p)).idem (idxOf p)).val
      isPrimitive := fun p ↦
        isPrimitiveIdempotent_val_of_peirceOne ((G ((eigvals x).ofLp p)).isPrimitive (idxOf p))
      orthogonal := fun p q hpq ↦ by
        by_cases hα : (eigvals x).ofLp p = (eigvals x).ofLp q
        · generalize h1 : (eigvals x).ofLp p = α at hα ⊢
          have h2 : (eigvals x).ofLp q = α := hα.symm
          have hrel_ne : relIndex x p ≠ relIndex x q := hpq.lt_or_gt.elim
            (fun h ↦ ne_of_lt (relIndex_lt_of_lt_of_eigvals_eq h (h1.trans h2.symm)))
            (fun h ↦ ne_of_gt (relIndex_lt_of_lt_of_eigvals_eq h (h2.trans h1.symm)))
          have hcast : ∀ (r : Fin (jordanRank J)) (hr : (eigvals x).ofLp r = α),
              ((G ((eigvals x).ofLp r)).idem (idxOf r)).val =
                ((G α).idem ⟨relIndex x r, hr ▸ hidx_lt r⟩).val := by rintro r rfl; rfl
          rw [hcast p h1, hcast q h2]
          exact congrArg PeirceOne.val ((G α).orthogonal fun h ↦ hrel_ne (congrArg Fin.val h))
        · have hm₂ : ((G ((eigvals x).ofLp q)).idem (idxOf q)).val ∈
              peirceZero ℝ (e ((eigvals x).ofLp p)) := by
            rw [mem_peirceZero_iff, mul_comm]
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (he_idem _) ((G _).idem _).mem
              ((mem_peirceZero_iff ℝ).mpr (he_orth _ _ (Ne.symm hα)))
          exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (he_idem _)
            ((G _).idem _).mem hm₂
      sum_eq_one := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := (eigvals x).ofLp)
          (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p))]
        calc ∑ α ∈ S, ∑ p ∈ B α, ((G ((eigvals x).ofLp p)).idem (idxOf p)).val
            = ∑ α ∈ S, e α := Finset.sum_congr rfl fun α hα ↦ by
                rw [hsum_block α hα _ (fun k ↦ ((G α).idem k).val) (fun p hp ↦ by
                  have hpeq : (eigvals x).ofLp p = α := (Finset.mem_filter.mp hp).2
                  revert hp; cases hpeq; intro _; rfl), ← peirceOne_sum_val, (G α).sum_eq_one]; rfl
          _ = 1 := by
              rw [Finset.sum_fiberwise_of_maps_to (t := S) (g := (eigvals x).ofLp)
                (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)), F₀.sum_eq_one] }
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) := eigvals x + eigvalsDirDeriv x z
  have hDiag : x + ∑ α ∈ S, quadOp ℝ (e α) z = Diag u H := by
    rw [← hx_sum, ← Finset.sum_add_distrib, Diag_def,
      ← Finset.sum_fiberwise_of_maps_to (t := S) (g := (eigvals x).ofLp)
        (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hsum_block α hα _ (fun k ↦ (α + (eigvals (quadOpPeirceOne (he_idem α) z)).ofLp k) •
        ((G α).idem k).val) (fun p hp ↦ by
          have hpeq : (eigvals x).ofLp p = α := (Finset.mem_filter.mp hp).2
          change ((eigvals x).ofLp p + (eigvalsDirDeriv x z).ofLp p) •
            ((G ((eigvals x).ofLp p)).idem (idxOf p)).val = _
          rw [eigvalsDirDeriv_apply]; revert hp; cases hpeq; intro _; rfl)]
    simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    congr 1
    · rw [← peirceOne_sum_val, (G α).sum_eq_one]; rfl
    · have hGw := congrArg PeirceOne.val (hG α).1
      rw [← eigvals_eq_diag_of_mem_frames (hG α), Diag_def, peirceOne_sum_val] at hGw; exact hGw
  have hu_anti : Antitone u.ofLp := fun p q hpq ↦ by
    change (eigvals x).ofLp q + (eigvalsDirDeriv x z).ofLp q ≤
      (eigvals x).ofLp p + (eigvalsDirDeriv x z).ofLp p
    rcases (eigvals_antitone x hpq).eq_or_lt with hEq | hlt
    · rw [hEq]
      have hrel_le : relIndex x p ≤ relIndex x q := hpq.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
        (fun hlt ↦ (relIndex_lt_of_lt_of_eigvals_eq hlt hEq.symm).le)
      have hq_eq : (eigvalsDirDeriv x z).ofLp q =
          (eigvals (quadOpPeirceOne (spectralIdem_isIdempotent x p) z)).ofLp
            ⟨relIndex x q, by
              rw [jordanRank_peirceOne_spectralIdem]
              simpa [eigvalBlock_def, hEq] using relIndex_lt_card x q⟩ :=
        eigvals_quadOpPeirceOne_congr _ _ (spectralIdem_eq_of_eigvals_eq hEq) z _ _ rfl
      rw [hq_eq, eigvalsDirDeriv_apply]
      gcongr; exact eigvals_antitone _ (Fin.le_def.mpr hrel_le)
    · have hpq_mem : (p, q) ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hne : diffs.Nonempty := ⟨(p, q), hpq_mem⟩
      have hgap : 2 * δ ≤ (eigvals x).ofLp p - (eigvals x).ofLp q := by
        have hinf := Finset.inf'_le (f := fun ab : Fin (jordanRank J) × Fin (jordanRank J) ↦
          (eigvals x).ofLp ab.1 - (eigvals x).ofLp ab.2) hpq_mem
        have hδ_eq : δ =
            (diffs.inf' hne fun ab ↦ (eigvals x).ofLp ab.1 - (eigvals x).ofLp ab.2) / 2 := by
          simp [δ, hne]
        linarith
      linarith [(abs_le.mp (norm_eigvalsDirDeriv_apply_le x z p)).1,
        (abs_le.mp (norm_eigvalsDirDeriv_apply_le x z q)).2]
  rw [hDiag, eigvals_Diag]; ext p
  exact congrFun (TauCeti.decSort_eq_self_of_antitone hu_anti) p

/-- **Quadratic first-order remainder bound for `eigvals`**: for every `x : J`, there exist
`δ > 0` and `M ≥ 0` such that
`‖eigvals (x + z) - eigvals x - eigvalsDirDeriv x z‖ ≤ M * ‖z‖ ^ 2` for all `‖z‖ < δ`. -/
theorem exists_quadratic_remainder_eigvalsDirDeriv (x : J) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ z : J, ‖z‖ < δ →
      ‖eigvals (x + z) - eigvals x - eigvalsDirDeriv x z‖ ≤ M * ‖z‖ ^ 2 := by
  classical
  let S := Finset.univ.image (eigvals x).ofLp; let F₀ := (frames_nonempty x).choose
  let e : ℝ → J := fun α ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ (eigvals x).ofLp i = α), F₀.idem i
  obtain ⟨he_idem, he_orth, he_sum, hx_sum⟩ := spectralBlock_props x
  obtain ⟨D, hD_deriv, hD_cancel⟩ := exists_derivation_cancel_offDiag
    (fun α _ ↦ he_idem α) (fun α _ β _ h ↦ he_orth α β h) he_sum x hx_sum
  obtain ⟨δ₁, hδ₁, hdiag_eq⟩ := exists_eigvals_add_blockDiag_eq x
  let C : ℝ := ‖D‖; let M : ℝ := C ^ 2 * Real.exp C * (‖x‖ + 1) + C
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, M, by positivity, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < δ₁ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_le1 : ‖z‖ ≤ 1 := (lt_of_lt_of_le hz (min_le_right _ _)).le
  let zDiag := ∑ α ∈ S, quadOp ℝ (e α) z; let T := -D z
  have hT_deriv : ∀ a b : J, T (a * b) = T a * b + a * T b := fun a b ↦ by
    simp only [T, neg_apply, hD_deriv z a b, neg_mul, mul_neg, neg_add]
  have hTx : T x = zDiag - z := by
    simp only [T, neg_apply, hD_cancel z, zDiag, S, e, F₀, neg_sub]
  have heig_inv : eigvals ((NormedSpace.exp T : J →L[ℝ] J) (x + z)) = eigvals (x + z) :=
    eigvals_exp_derivation T hT_deriv (x + z)
  have hdiff_eq : (NormedSpace.exp T : J →L[ℝ] J) (x + z) - (x + zDiag) =
      ((NormedSpace.exp T : J →L[ℝ] J) - 1 - T) (x + z) + T z := by
    simp only [sub_apply, one_apply_eq_self, map_add, hTx]; abel
  have hT_norm : ‖T‖ ≤ C * ‖z‖ := by rw [norm_neg]; exact D.le_opNorm z
  have hT_leC : ‖T‖ ≤ C :=
    hT_norm.trans ((mul_le_mul_of_nonneg_left hz_le1 (norm_nonneg D)).trans_eq (mul_one C))
  have hrem_norm : ‖(NormedSpace.exp T : J →L[ℝ] J) (x + z) - (x + zDiag)‖ ≤ M * ‖z‖ ^ 2 := by
    rw [hdiff_eq]
    have h1 : ‖((NormedSpace.exp T : J →L[ℝ] J) - 1 - T) (x + z)‖ ≤
        C ^ 2 * Real.exp C * (‖x‖ + 1) * ‖z‖ ^ 2 := by
      have hxz : ‖x + z‖ ≤ ‖x‖ + 1 := (norm_add_le x z).trans (add_le_add_right hz_le1 ‖x‖)
      have hTsq : ‖T‖ ^ 2 ≤ C ^ 2 * ‖z‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg T) hT_norm
        nlinarith [sq_nonneg ‖T‖, sq_nonneg C, sq_nonneg ‖z‖]
      have hexp_le : Real.exp ‖T‖ ≤ Real.exp C := Real.exp_le_exp.mpr hT_leC
      calc ‖((NormedSpace.exp T : J →L[ℝ] J) - 1 - T) (x + z)‖
          ≤ ‖(NormedSpace.exp T : J →L[ℝ] J) - 1 - T‖ * ‖x + z‖ :=
              ((NormedSpace.exp T : J →L[ℝ] J) - 1 - T).le_opNorm _
        _ ≤ (‖T‖ ^ 2 * Real.exp ‖T‖) * (‖x‖ + 1) :=
              mul_le_mul (norm_exp_sub_one_sub_le T) hxz (norm_nonneg _) (by positivity)
        _ ≤ (C ^ 2 * ‖z‖ ^ 2 * Real.exp C) * (‖x‖ + 1) := by gcongr
        _ = C ^ 2 * Real.exp C * (‖x‖ + 1) * ‖z‖ ^ 2 := by ring
    have h2 : ‖T z‖ ≤ C * ‖z‖ ^ 2 :=
      (T.le_opNorm z).trans
        ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg z)).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [M]; ring))
  calc ‖eigvals (x + z) - eigvals x - eigvalsDirDeriv x z‖
      = ‖eigvals ((NormedSpace.exp T : J →L[ℝ] J) (x + z)) - eigvals (x + zDiag)‖ := by
          rw [sub_sub, heig_inv, hdiag_eq z hz1]
    _ ≤ ‖(NormedSpace.exp T : J →L[ℝ] J) (x + z) - (x + zDiag)‖ := norm_eigvals_sub_le _ _
    _ ≤ M * ‖z‖ ^ 2 := hrem_norm

/-- **Bouligand uniform first-order differentiability of `eigvals` (Paper Lemma 4(ii))**, in
`Asymptotics.IsLittleO` form: `eigvals (x + z) - eigvals x - eigvalsDirDeriv x z = o(z)` as
`z → 0`. -/
theorem isLittleO_eigvals_sub_dirDeriv (x : J) :
    (fun z : J ↦ eigvals (x + z) - eigvals x - eigvalsDirDeriv x z) =o[𝓝 (0 : J)] (id : J → J) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, M, hM, hbound⟩ := exists_quadratic_remainder_eigvalsDirDeriv x
  have hr : 0 < min δ (c / (M + 1)) := lt_min hδ (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : J) hr] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hMz : M * ‖z‖ ≤ c := by
    have h1 : (M + 1) * ‖z‖ ≤ c :=
      (le_div_iff₀' (by linarith)).mp (lt_of_lt_of_le hz (min_le_right _ _)).le
    nlinarith [norm_nonneg z]
  calc ‖eigvals (x + z) - eigvals x - eigvalsDirDeriv x z‖
      ≤ M * ‖z‖ ^ 2 := hbound z (lt_of_lt_of_le hz (min_le_left _ _))
    _ = (M * ‖z‖) * ‖z‖ := by ring
    _ ≤ c * ‖id z‖ := mul_le_mul_of_nonneg_right hMz (norm_nonneg z)

/-- **Bouligand uniform first-order limit (Paper Lemma 4(ii))**:
`‖z‖⁻¹ • (eigvals (x + z) - eigvals x - eigvalsDirDeriv x z) → 0` as `z → 0`, `z ≠ 0`. -/
theorem tendsto_inv_norm_smul_eigvals_sub_dirDeriv (x : J) :
    Tendsto (fun z : J ↦ ‖z‖⁻¹ • (eigvals (x + z) - eigvals x - eigvalsDirDeriv x z))
      (𝓝[≠] (0 : J)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo := (Asymptotics.isLittleO_iff.mp (isLittleO_eigvals_sub_dirDeriv x)) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with z hz hzne
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖z‖⁻¹ * ‖eigvals (x + z) - eigvals x - eigvalsDirDeriv x z‖
      ≤ ‖z‖⁻¹ * ((ε / 2) * ‖z‖) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hzpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Directional derivative of `eigvals` (Baes Thm. 36 / Paper Thm. 7)**: for all `x, z : J`,
`t⁻¹ • (eigvals (x + t • z) - eigvals x) → eigvalsDirDeriv x z` as `t → 0⁺`. -/
theorem tendsto_eigvals_dirDeriv (x z : J) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (eigvals (x + t • z) - eigvals x))
      (𝓝[>] (0 : ℝ)) (𝓝 (eigvalsDirDeriv x z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, M, hM, hbound⟩ := exists_quadratic_remainder_eigvalsDirDeriv x
  have hr : 0 < min (δ / (‖z‖ + 1)) (ε / (M * ‖z‖ ^ 2 + 1)) :=
    lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hr] with t ⟨htpos, htr⟩
  have htz : ‖t • z‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : t * (‖z‖ + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le htr (min_le_left _ _))
    nlinarith
  have ht2 : t < ε / (M * ‖z‖ ^ 2 + 1) := lt_of_lt_of_le htr (min_le_right _ _)
  have hsub : t⁻¹ • (eigvals (x + t • z) - eigvals x) - eigvalsDirDeriv x z =
      t⁻¹ • (eigvals (x + t • z) - eigvals x - eigvalsDirDeriv x (t • z)) := by
    rw [eigvalsDirDeriv_smul_nonneg x z htpos.le]
    conv_rhs => rw [smul_sub, inv_smul_smul₀ htpos.ne']
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
  calc t⁻¹ * ‖eigvals (x + t • z) - eigvals x - eigvalsDirDeriv x (t • z)‖
      ≤ t⁻¹ * (M * ‖t • z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound (t • z) htz) (inv_nonneg.mpr htpos.le)
    _ = M * ‖z‖ ^ 2 * t := by rw [norm_smul, Real.norm_of_nonneg htpos.le]; field_simp
    _ < (M * ‖z‖ ^ 2 + 1) * (ε / (M * ‖z‖ ^ 2 + 1)) :=
        lt_of_le_of_lt (by nlinarith) (mul_lt_mul_of_pos_left ht2 (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Coordinatewise directional derivative of the `p`-th largest eigenvalue (Baes Thm. 36 /
Paper Thm. 7)**:
`t⁻¹ * ((eigvals (x + t • z)).ofLp p - (eigvals x).ofLp p) → (eigvalsDirDeriv x z).ofLp p` as
`t → 0⁺`. -/
theorem tendsto_eigvals_apply_dirDeriv (x z : J) (p : Fin (jordanRank J)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((eigvals (x + t • z)).ofLp p - (eigvals x).ofLp p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((eigvalsDirDeriv x z).ofLp p)) := by
  have hcont := ((PiLp.continuous_apply 2 (fun _ : Fin (jordanRank J) ↦ ℝ) p).continuousAt
    (x := eigvalsDirDeriv x z)).tendsto
  simpa only [Function.comp_def, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul] using hcont.comp (tendsto_eigvals_dirDeriv x z)

private lemma majorizedBy_comp_finCongr {m n : ℕ} (h : m = n) {u v : Fin n → ℝ}
    (huv : TauCeti.MajorizedBy u v) :
    TauCeti.MajorizedBy (u ∘ finCongr h) (v ∘ finCongr h) := by
  subst h; simpa using huv

/-- **Block-diagonal majorization (Paper Theorem 14 / `theo:diag_eig`)**: for every `x, z : J` and
every ordered Jordan frame `F ∈ frames x`, `diag z F` lies in the convex hull of the stabilizer
orbit `{P (eigvalsDirDeriv x z) | P ∈ stabPerm (eigvals x)}`. -/
theorem diag_mem_convexHull_stabPerm_eigvalsDirDeriv {x : J}
    {F : JordanFrame J (jordanRank J)} (hF : F ∈ frames x) (z : J) :
    diag z F ∈ convexHull ℝ
      ((fun σ : Equiv.Perm (Fin (jordanRank J)) ↦
          WithLp.toLp 2 ((eigvalsDirDeriv x z).ofLp ∘ σ)) ''
        VariationalAnalysis.stabPerm (eigvals x).ofLp) := by
  classical
  refine VariationalAnalysis.mem_convexHull_stabilizer_of_block_majorized_euclideanSpace fun α ↦ ?_
  let B : Finset (Fin (jordanRank J)) := Finset.univ.filter fun i ↦ (eigvals x).ofLp i = α
  by_cases hB : B.Nonempty
  · obtain ⟨p, hp⟩ := hB
    have hpα : (eigvals x).ofLp p = α := (Finset.mem_filter.mp hp).2
    have hBeq : B = eigvalBlock x p := by simp only [B, eigvalBlock_def, hpα]
    have hcard : B.card = jordanRank (PeirceOne (spectralIdem_isIdempotent x p)) := by
      rw [jordanRank_peirceOne_spectralIdem, hBeq]
    let eB : Fin B.card ≃ {i : Fin (jordanRank J) // i ∈ B} :=
      (finCongr (congrArg Finset.card hBeq)).trans
        ((relIndexEquiv x p).trans (Equiv.subtypeEquivRight fun i ↦ by rw [hBeq]))
    let Fp_raw := spectralBlockFrame hF p (relIndexEquiv x p)
    let eRank := finCongr (jordanRank_peirceOne_spectralIdem x p)
    let Fp : JordanFrame (PeirceOne (spectralIdem_isIdempotent x p))
        (jordanRank (PeirceOne (spectralIdem_isIdempotent x p))) :=
      { idem := fun k ↦ Fp_raw.idem (eRank k)
        isPrimitive := fun k ↦ Fp_raw.isPrimitive (eRank k)
        orthogonal := fun _ _ hne ↦ Fp_raw.orthogonal (eRank.injective.ne hne)
        sum_eq_one := (Equiv.sum_comp eRank Fp_raw.idem).trans Fp_raw.sum_eq_one }
    let zp := quadOpPeirceOne (spectralIdem_isIdempotent x p) z
    let eFin := finCongr hcard
    have hu_eq : (fun j : Fin B.card ↦ (diag z F).ofLp (eB j).val) = (diag zp Fp).ofLp ∘ eFin := by
      ext j
      change ⟪z, F.idem (eB j).val⟫_ℝ = ⟪zp, Fp.idem (eFin j)⟫_ℝ
      have hval : (Fp.idem (eFin j)).val = F.idem (eB j).val := rfl
      rw [PeirceOne.inner_eq, quadOpPeirceOne_val, hval,
        EuclideanJordanAlgebra.isSymmetric_quadOp (spectralIdem x p) z (F.idem (eB j).val)]
      have hmem1 : F.idem (eB j).val ∈ peirceOne ℝ (spectralIdem x p) :=
          hval ▸ (Fp.idem (eFin j)).mem
      rw [quadOp_apply, (spectralIdem_isIdempotent x p).eq, (mem_peirceOne_iff ℝ).mp hmem1,
        (mem_peirceOne_iff ℝ).mp hmem1, two_smul, add_sub_cancel_right]
    have hv_eq : (fun j : Fin B.card ↦ (eigvalsDirDeriv x z).ofLp (eB j).val) =
        (eigvals zp).ofLp ∘ eFin := funext fun j ↦
      eigvals_quadOpPeirceOne_congr _ _
        (spectralIdem_eq_of_eigvals_eq ((Finset.mem_filter.mp
            (eB j).property).2.trans hpα.symm)) z _ _
        ((relIndex_relIndexEquiv x p (finCongr (congrArg Finset.card hBeq) j)).trans rfl)
    exact ⟨eB, by
      rw [hu_eq, hv_eq]
      exact majorizedBy_comp_finCongr hcard (diag_majorizedBy_eigvals zp Fp)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    let eB := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    have hemp : IsEmpty (Fin B.card) := by rw [hB, Finset.card_empty]; infer_instance
    refine ⟨eB, ?_⟩
    rw [show (fun j : Fin B.card ↦ (diag z F).ofLp (eB j).val) =
        (fun j ↦ (eigvalsDirDeriv x z).ofLp (eB j).val) from funext fun j ↦ (hemp.false j).elim]
    exact TauCeti.MajorizedBy.refl _

end DerivationExponential

/-! ### 4. Concrete `[Nontrivial]` witnesses on `DiagJordan 2` -/

section ConcreteWitnesses

namespace DiagJordan

private lemma decSort_comp_finCongr {m n : ℕ} (h : m = n) (v : Fin n → ℝ) (i : Fin n) :
    TauCeti.decSort (fun j : Fin m ↦ v (Fin.cast h j)) (Fin.cast h.symm i) =
      TauCeti.decSort v i := by
  subst h; rfl

/-- Explicit eigenvalue vector of `⟨WithLp.toLp 2 ![1, 3]⟩ : DiagJordan 2`: sorting puts `3` before
`1`. -/
theorem eigvals_fin2_witness :
    let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![1, 3]⟩
    (eigvals x).ofLp (Fin.cast (jordanRank_diagJordan 2).symm 0) = 3 ∧
    (eigvals x).ofLp (Fin.cast (jordanRank_diagJordan 2).symm 1) = 1 := by
  intro x
  let h2 := jordanRank_diagJordan 2
  let F : JordanFrame (DiagJordan 2) (jordanRank (DiagJordan 2)) :=
    { idem := fun i ↦ basisIdem (Fin.cast h2 i)
      isPrimitive := fun i ↦ isPrimitiveIdempotent_basisIdem _
      orthogonal := fun _ _ hij ↦ (stdFrame 2).orthogonal (by simpa using hij)
      sum_eq_one := (Equiv.sum_comp (finCongr h2) (stdFrame 2).idem).trans (stdFrame 2).sum_eq_one }
  let u : EuclideanSpace ℝ (Fin (jordanRank (DiagJordan 2))) :=
    WithLp.toLp 2 fun i ↦ x.toLp.ofLp (Fin.cast h2 i)
  have hx : x = Diag u F := DiagJordan.ext (by
    ext k
    have hsum : ∀ (s : Finset (Fin (jordanRank (DiagJordan 2))))
        (f : Fin (jordanRank (DiagJordan 2)) → DiagJordan 2),
        (∑ i ∈ s, f i).toLp.ofLp k = ∑ i ∈ s, (f i).toLp.ofLp k := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [Diag_def, hsum, Finset.sum_eq_single (Fin.cast h2.symm k)]
    · simp [u, F]
    · intro i _ hik
      have hne : k ≠ Fin.cast h2 i := fun h ↦ hik (by rw [h]; ext; simp)
      simp [u, F, hne]
    · intro hk; exact (hk (Finset.mem_univ _)).elim)
  rw [hx, eigvals_Diag]
  change TauCeti.decSort (fun j ↦ (![1, 3] : Fin 2 → ℝ) (Fin.cast h2 j)) (Fin.cast h2.symm 0) = 3 ∧
    TauCeti.decSort (fun j ↦ (![1, 3] : Fin 2 → ℝ) (Fin.cast h2 j)) (Fin.cast h2.symm 1) = 1
  rw [decSort_comp_finCongr h2 ![1, 3] 0, decSort_comp_finCongr h2 ![1, 3] 1, TauCeti.decSort_fin2]
  norm_num

/-- At the repeated-eigenvalue point `1 : DiagJordan 2`, the directional derivative
`eigvalsDirDeriv 1 z` equals `eigvals z` (exhibiting nontrivial nonlinear order-statistic
directional differentiability). -/
theorem eigvalsDirDeriv_one_fin2 (z : DiagJordan 2) :
    eigvalsDirDeriv (1 : DiagJordan 2) z = eigvals z := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (eigvals ((1 : DiagJordan 2) + t • z) - eigvals (1 : DiagJordan 2)) = eigvals z := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show (1 : DiagJordan 2) + t • z = t • z + (1 : ℝ) • 1 by rw [one_smul, add_comm],
      eigvals_add_smul_one, eigvals_one, add_sub_cancel_right,
      eigvals_smul_nonneg (le_of_lt ht), inv_smul_smul₀ (ne_of_gt ht)]
  exact tendsto_nhds_unique (tendsto_eigvals_dirDeriv (1 : DiagJordan 2) z)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end DiagJordan

end ConcreteWitnesses

end CommJordan
