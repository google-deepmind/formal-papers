module

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Counting, Blocking Sets, Bose–Burton Bound, and Spanning Tangent Lines

Finite projective counting utilities, projective blocking sets, the Bose–Burton lower bound, and
tangent line pencils and spanning theorems in projective spaces `ℙ K V` over division rings, fields,
and finite fields.

## Main declarations

* `Projectivization.qSum`: the geometric sum $\sum_{i=0}^{k-1} q^i$ counting points in
  $\mathrm{PG}(k - 1, q)$ without natural-number division, together with `qSum_zero`, `qSum_succ`,
  `mul_sub_one_qSum`, `qSum_strictMono`, and `ncard_subspace_eq_qSum`.
* `Projectivization.linePencil`: the pencil of projective lines (`finrank = 2`) through a point
  `p : ℙ K V`, together with `linePencil_pairwiseDisjoint`, `biUnion_linePencil_diff_singleton`,
  and `ncard_linePencil`.
* `Projectivization.IsBlockingSet`: predicate stating that a point set `B : Set (ℙ K V)` meets
  every projective subspace of vector dimension `k`, with monotonicity, `semilinearMapEquiv` /
  `mapEquiv` invariance, and subspace blocking `isBlockingSet_subspace_of_le`.
* `Projectivization.bose_burton_card_le`,
  `Projectivization.exists_disjoint_subspace_of_ncard_lt_qSum`: the **Bose–Burton theorem** (1966)
  establishing `qSum (Nat.card K) (Module.finrank K V - k + 1) ≤ B.ncard` for every `k`-blocking
  set `B` (`1 ≤ k ≤ Module.finrank K V`) over a finite field `K`.
* `Projectivization.IsTangentLineAt`, `Projectivization.IsTangentLineTo`: tangent lines to a point
  set `B ⊆ ℙ K V`, with `semilinearMapEquiv` / `mapEquiv` invariance.
* `Projectivization.exists_tangentLines_span_eq_top`,
  `Projectivization.exists_tangentLines_span_eq_top_of_secant_bound`: counting criteria producing
  `Module.finrank K V - 1` tangent lines at `p ∈ B` whose supremum is `⊤`.
* `Projectivization.exists_isBlockingSet_and_not_fin_three_zmod_two`,
  `Projectivization.exists_isTangentLineAt_and_not_fin_three_zmod_two`: concrete positive and
  negative witnesses in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Geometric Sum `qSum` and Finite Projective Subspace Counting -/

section QSum

/-- The geometric sum $\sum_{i=0}^{k-1} q^i$, giving the number of points in a projective
subspace of vector dimension `k` over a finite field of order `q` without natural-number
division. -/
def qSum (q k : ℕ) : ℕ := ∑ i ∈ Finset.range k, q ^ i

/-- Definitional unfolding of `Projectivization.qSum`. -/
theorem qSum_def (q k : ℕ) : qSum q k = ∑ i ∈ Finset.range k, q ^ i := rfl

@[simp, grind =] theorem qSum_zero (q : ℕ) : qSum q 0 = 0 := by simp [qSum]

@[grind =] theorem qSum_one (q : ℕ) : qSum q 1 = 1 := by simp [qSum]

@[simp, grind =] theorem qSum_succ (q k : ℕ) : qSum q (k + 1) = qSum q k + q ^ k := by
  rw [qSum_def, Finset.sum_range_succ, qSum_def]

/-- Horner recurrence `qSum q (k + 1) = q * qSum q k + 1`. -/
theorem qSum_succ_eq_mul_add_one (q k : ℕ) : qSum q (k + 1) = q * qSum q k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc qSum q (k + 2) = qSum q (k + 1) + q ^ (k + 1) := qSum_succ q (k + 1)
      _ = q * qSum q k + 1 + q * q ^ k := by rw [ih, pow_succ']
      _ = q * (qSum q k + q ^ k) + 1 := by ring
      _ = q * qSum q (k + 1) + 1 := by rw [qSum_succ]

/-- Fraction-free geometric sum identity `(q - 1) * qSum q k = q ^ k - 1` for `1 ≤ q`. -/
theorem mul_sub_one_qSum (q k : ℕ) (hq : 1 ≤ q) : (q - 1) * qSum q k = q ^ k - 1 := by
  have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  zify [hq, h1]; rw [qSum_def, Nat.cast_sum]
  simpa [mul_comm] using (geom_sum_mul (q : ℤ) k)

/-- For `1 ≤ q`, `qSum q` is strictly monotone in the dimension parameter `k`. -/
theorem qSum_strictMono {q : ℕ} (hq : 1 ≤ q) : StrictMono (qSum q) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [qSum_succ]; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))

/-- For `1 ≤ q` and `1 ≤ k`, `qSum q k` is positive. -/
theorem qSum_pos {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) : 0 < qSum q k := by
  simpa using qSum_strictMono hq hk

/-- The difference of consecutive `qSum` values is a single power of `q`. -/
theorem qSum_succ_sub (q k : ℕ) : qSum q (k + 1) - qSum q k = q ^ k := by
  rw [qSum_succ, Nat.add_sub_cancel_left]

end QSum

section FiniteProjectiveCounting

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma finite_projectivization_of_finite [Finite K] [FiniteDimensional K V] :
    Finite (ℙ K V) := by
  have : Finite V := Module.finite_of_finite K; infer_instance

private lemma finite_subspace_of_finite [Finite K] [FiniteDimensional K V] :
    Finite (Subspace K V) := by
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  exact Finite.of_injective (fun L : Subspace K V ↦ (L : Set (ℙ K V))) SetLike.coe_injective

/-- In a finite-dimensional vector space `V` over a finite field `K`, the point cardinality of a
projective subspace `S : Subspace K V` equals `qSum (Nat.card K) (Module.finrank K S.submodule)`. -/
theorem ncard_subspace_eq_qSum [Finite K] [FiniteDimensional K V] (S : Subspace K V) :
    (S : Set (ℙ K V)).ncard = qSum (Nat.card K) (Module.finrank K S.submodule) := by
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have himg : map S.submodule.subtype S.submodule.subtype_injective ''
      (Set.univ : Set (ℙ K S.submodule)) = (S : Set (ℙ K V)) := by
    ext p; simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using ind with | h v hv => rw [map_mk, ← Subspace.mem_submodule_iff S]; exact
          v.property
    · intro hpS; induction p using ind with | h v hv =>
      have hvS : v ∈ S.submodule := (Subspace.mem_submodule_iff S hv).mpr hpS
      exact ⟨mk K ⟨v, hvS⟩ (fun h ↦ hv (congrArg Subtype.val h)), map_mk _ _ _ _⟩
  rw [← himg, Set.ncard_image_of_injective _
      (map_injective S.submodule.subtype S.submodule.subtype_injective),
    Set.ncard_univ, card_of_finrank K S.submodule rfl, qSum_def]

/-- Total number of points in `ℙ K V` over a finite field `K` and finite-dimensional `V`. -/
theorem ncard_univ_eq_qSum [Finite K] [FiniteDimensional K V] :
    (Set.univ : Set (ℙ K V)).ncard = qSum (Nat.card K) (Module.finrank K V) := by
  have h := ncard_subspace_eq_qSum (⊤ : Subspace K V)
  rwa [Subspace.coe_top, Subspace.submodule.map_top, finrank_top] at h

private lemma ncard_line_eq_add_one [Finite K] [FiniteDimensional K V] {L : Subspace K V}
    (hL : Module.finrank K L.submodule = 2) :
    (L : Set (ℙ K V)).ncard = Nat.card K + 1 := by
  rw [ncard_subspace_eq_qSum, hL, qSum_succ, qSum_one, pow_one, add_comm]

end FiniteProjectiveCounting

/-! ### Pencils of Projective Lines and Hyperplanes Through a Point -/

section LinePencil

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The pencil of projective lines (`Module.finrank K L.submodule = 2`) passing through `p`. -/
def linePencil (p : ℙ K V) : Set (Subspace K V) :=
  {L : Subspace K V | p ∈ L ∧ Module.finrank K L.submodule = 2}

/-- Definitional unfolding of `Projectivization.linePencil`. -/
theorem linePencil_def (p : ℙ K V) :
    linePencil p = {L : Subspace K V | p ∈ L ∧ Module.finrank K L.submodule = 2} := rfl

@[simp, grind =] theorem mem_linePencil_iff {p : ℙ K V} {L : Subspace K V} :
    L ∈ linePencil p ↔ p ∈ L ∧ Module.finrank K L.submodule = 2 := Iff.rfl

/-- If `q ≠ p`, then `joinLine p q` belongs to `linePencil p`. -/
theorem joinLine_mem_linePencil {p q : ℙ K V} (hpq : q ≠ p) :
    joinLine p q ∈ linePencil p :=
  ⟨mem_joinLine_left p q, finrank_submodule_joinLine_eq_two_iff.mpr hpq.symm⟩

/-- A line `L ∈ linePencil p` containing a second point `q ≠ p` must equal `joinLine p q`. -/
theorem eq_joinLine_of_mem_linePencil {p q : ℙ K V} {L : Subspace K V}
    (hL : L ∈ linePencil p) (hq : q ∈ L) (hpq : q ≠ p) : L = joinLine p q := by
  have hle : joinLine p q ≤ L := joinLine_le_iff.mpr ⟨hL.1, hq⟩
  have : Module.Finite K L.submodule := Module.finite_of_finrank_eq_succ hL.2
  apply Subspace.submodule.injective
  exact (Submodule.eq_of_le_of_finrank_eq (Subspace.submodule.monotone hle)
    ((finrank_submodule_joinLine_eq_two_iff.mpr hpq.symm).trans hL.2.symm)).symm

/-- Distinct lines in `linePencil p` meet only at `p`, so their punctured point sets
`(L : Set (ℙ K V)) \ {p}` are pairwise disjoint. -/
theorem linePencil_pairwiseDisjoint (p : ℙ K V) :
    (linePencil p).PairwiseDisjoint (fun L ↦ (L : Set (ℙ K V)) \ {p}) := by
  intro L₁ hL₁ L₂ hL₂ hne
  change Disjoint ((L₁ : Set (ℙ K V)) \ {p}) ((L₂ : Set (ℙ K V)) \ {p})
  rw [Set.disjoint_left]
  rintro q ⟨hq₁, hqp⟩ ⟨hq₂, _⟩
  have hpq : q ≠ p := by simpa [Set.mem_singleton_iff] using hqp
  exact hne ((eq_joinLine_of_mem_linePencil hL₁ hq₁ hpq).trans
    (eq_joinLine_of_mem_linePencil hL₂ hq₂ hpq).symm)

/-- The punctured lines `(L : Set (ℙ K V)) \ {p}` for `L ∈ linePencil p` cover `Set.univ \ {p}`. -/
theorem biUnion_linePencil_diff_singleton (p : ℙ K V) :
    (⋃ L ∈ linePencil p, (L : Set (ℙ K V)) \ {p}) = Set.univ \ {p} := by
  ext q; simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, true_and]
  exact ⟨fun ⟨_, _, _, hqp⟩ ↦ hqp, fun hqp ↦
    ⟨joinLine p q, joinLine_mem_linePencil hqp, mem_joinLine_right p q, hqp⟩⟩

end LinePencil

section LinePencilFinite

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given a point `p ∈ S` of a projective subspace `S`, the lines through `p` contained in `S` have
cardinality `qSum (Nat.card K) (Module.finrank K S.submodule - 1)`. -/
theorem ncard_linePencil_le_subspace [Finite K] [FiniteDimensional K V] {S : Subspace K V}
    {p : ℙ K V} (hp : p ∈ S) :
    {L ∈ linePencil p | L ≤ S}.ncard = qSum (Nat.card K) (Module.finrank K S.submodule - 1) := by
  classical
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Subspace K V) := finite_subspace_of_finite
  have hpos : 1 ≤ Module.finrank K S.submodule := by
    have hle : p.submodule ≤ S.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le S.submodule p).mp
        (by simpa [Subspace.submodule.symm_apply_apply] using hp)
    simpa [p.finrank_submodule] using Submodule.finrank_mono hle
  have hq : 1 < Nat.card K := Finite.one_lt_card
  set T : Set (Subspace K V) := {L ∈ linePencil p | L ≤ S}
  let s : Finset (Subspace K V) := (Set.toFinite T).toFinset
  let f : Subspace K V → Finset (ℙ K V) := fun L ↦ (Set.toFinite ((L : Set (ℙ K V)) \ {p})).toFinset
  have hdisj : (s : Set (Subspace K V)).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (f L₁) (f L₂); rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint p
      ((Set.Finite.mem_toFinset _).mp hL₁).1 ((Set.Finite.mem_toFinset _).mp hL₂).1 hne)
      ((Set.Finite.mem_toFinset _).mp hx₁) ((Set.Finite.mem_toFinset _).mp hx₂)
  have hbiUnion : s.biUnion f = (Set.toFinite ((S : Set (ℙ K V)) \ {p})).toFinset := by
    ext q; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff,
      Set.mem_singleton_iff, SetLike.mem_coe, s, f, T, Set.mem_ofPred_eq]
    exact ⟨fun ⟨L, ⟨_, hLS⟩, hqL, hqp⟩ ↦ ⟨hLS hqL, hqp⟩, fun ⟨hqS, hqp⟩ ↦
      ⟨joinLine p q, ⟨joinLine_mem_linePencil hqp, joinLine_le_iff.mpr ⟨hp, hqS⟩⟩,
        mem_joinLine_right p q, hqp⟩⟩
  have hcard_each : ∀ L ∈ s, (f L).card = Nat.card K := by
    intro L hL
    have hLp : L ∈ linePencil p := ((Set.Finite.mem_toFinset _).mp hL).1
    have hdiff : ((L : Set (ℙ K V)) \ {p}).ncard = (L : Set (ℙ K V)).ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hLp.1), Set.ncard_singleton]
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hdiff, ncard_line_eq_add_one hLp.2]; omega
  have hsum : ((S : Set (ℙ K V)) \ {p}).ncard = T.ncard * Nat.card K := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbiUnion, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hlhs : ((S : Set (ℙ K V)) \ {p}).ncard =
      Nat.card K * qSum (Nat.card K) (Module.finrank K S.submodule - 1) := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp), Set.ncard_singleton,
      ncard_subspace_eq_qSum]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm, Nat.add_sub_cancel, qSum_succ_eq_mul_add_one, Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card K) (by linarith)

/-- In a finite-dimensional space `V` over a finite field `K`, the number of projective lines
through a point `p : ℙ K V` is `qSum (Nat.card K) (Module.finrank K V - 1)`. -/
theorem ncard_linePencil [Finite K] [FiniteDimensional K V] (p : ℙ K V) :
    (linePencil p).ncard = qSum (Nat.card K) (Module.finrank K V - 1) := by
  have hp : p ∈ (⊤ : Subspace K V) := by rw [← SetLike.mem_coe, Subspace.coe_top]; trivial
  have h := ncard_linePencil_le_subspace hp
  rw [Subspace.submodule.map_top, finrank_top] at h
  rwa [show {L ∈ linePencil p | L ≤ (⊤ : Subspace K V)} = linePencil p by ext L; simp] at h

/-- Over a finite field `K` and finite-dimensional `V` (`1 ≤ Module.finrank K V`), the number of
hyperplanes (`finrank = finrank K V - 1`) containing a subspace `S` equals
`qSum (Nat.card K) (Module.finrank K V - Module.finrank K S.submodule)`. -/
theorem ncard_hyperplanes_containing [Finite K] [FiniteDimensional K V] (S : Subspace K V)
    (hV : 1 ≤ Module.finrank K V) :
    {H : Subspace K V | S ≤ H ∧ Module.finrank K H.submodule = Module.finrank K V - 1}.ncard =
      qSum (Nat.card K) (Module.finrank K V - Module.finrank K S.submodule) := by
  have : Finite (Subspace K V) := finite_subspace_of_finite
  have : Finite (ℙ K (Module.Dual K V)) := finite_projectivization_of_finite
  have hfin_dual : Module.finrank K S.dualAnnihilator.submodule =
      Module.finrank K V - Module.finrank K S.submodule := by
    have := Subspace.finrank_submodule_add_finrank_dualAnnihilator S; omega
  rw [← hfin_dual, ← ncard_subspace_eq_qSum S.dualAnnihilator]
  let f : ℙ K (Module.Dual K V) → Subspace K V := fun φ ↦ (Subspace.span {φ}).dualCoannihilator
  have hfinj : Function.Injective f := by
    intro φ₁ φ₂ h
    have h' := congrArg Subspace.dualAnnihilator h
    dsimp only [f] at h'
    rw [Subspace.dualAnnihilator_dualCoannihilator,
      Subspace.dualAnnihilator_dualCoannihilator] at h'
    have hsub := congrArg Subspace.submodule h'
    simp only [Subspace.submodule_span_singleton] at hsub
    exact submodule_injective hsub
  have himg : f '' (S.dualAnnihilator : Set (ℙ K (Module.Dual K V))) =
      {H : Subspace K V | S ≤ H ∧ Module.finrank K H.submodule = Module.finrank K V - 1} := by
    ext H; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      have hSH : S ≤ (Subspace.span {φ}).dualCoannihilator := by
        rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
          Subspace.dualAnnihilator_dualCoannihilator]
        exact Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hφ)
      have h := Subspace.finrank_submodule_add_finrank_dualCoannihilator (Subspace.span {φ})
      rw [Subspace.submodule_span_singleton, φ.finrank_submodule] at h
      exact ⟨hSH, by omega⟩
    · rintro ⟨hSH, hHdim⟩
      have hdual_dim : Module.finrank K H.dualAnnihilator.submodule = 1 := by
        have := Subspace.finrank_submodule_add_finrank_dualAnnihilator H; omega
      let φ : ℙ K (Module.Dual K V) := mk'' H.dualAnnihilator.submodule hdual_dim
      have hspan : Subspace.span {φ} = H.dualAnnihilator :=
        Subspace.submodule.injective (by rw [Subspace.submodule_span_singleton, submodule_mk''])
      have hφS : φ ∈ S.dualAnnihilator :=
        (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hSH)
          (hspan ▸ Subspace.subset_span {φ} (Set.mem_singleton φ))
      exact ⟨φ, hφS, by rw [hspan, Subspace.dualCoannihilator_dualAnnihilator]⟩
  rw [← himg, Set.ncard_image_of_injective _ hfinj]

end LinePencilFinite

/-! ### Projective Blocking Sets and the Bose–Burton Theorem -/

section BlockingSet

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma finrank_semilinearEquiv_eq {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    Module.finrank K V = Module.finrank L W := by
  have hbij : Function.Bijective σ :=
    ⟨Function.LeftInverse.injective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := τ) (σ' := σ),
      Function.RightInverse.surjective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ)⟩
  have hr := lift_rank_eq_of_equiv_equiv σ e.toAddEquiv hbij (fun r m ↦ e.map_smulₛₗ r m)
  simpa [Module.finrank] using congrArg Cardinal.toNat hr

private lemma exists_submodule_le_finrank_eq {M : Type*} [AddCommGroup M] [Module K M]
    (U : Submodule K M) [Module.Finite K U] {k : ℕ} (hk : k ≤ Module.finrank K U) :
    ∃ W ≤ U, Module.finrank K W = k := by
  let b := Module.finBasis K U
  let W₀ : Submodule K U := Submodule.span K (Set.range (fun i : Fin k ↦ b (Fin.castLE hk i)))
  have hli : LinearIndependent K (fun i : Fin k ↦ b (Fin.castLE hk i)) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hk)
  refine ⟨W₀.map U.subtype, Submodule.map_subtype_le U W₀, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- A subset `B ⊆ ℙ K V` is a projective `k`-blocking set (with respect to vector dimension `k`) if
`B` meets every projective subspace `S : Subspace K V` of vector dimension `k`. -/
def IsBlockingSet (k : ℕ) (B : Set (ℙ K V)) : Prop :=
  ∀ S : Subspace K V, Module.finrank K S.submodule = k → ((S : Set (ℙ K V)) ∩ B).Nonempty

/-- Definitional unfolding of `Projectivization.IsBlockingSet`. -/
theorem isBlockingSet_def (k : ℕ) (B : Set (ℙ K V)) :
    IsBlockingSet k B ↔
      ∀ S : Subspace K V, Module.finrank K S.submodule = k → ((S : Set (ℙ K V)) ∩ B).Nonempty :=
  Iff.rfl

@[simp, grind =] theorem isBlockingSet_iff {k : ℕ} {B : Set (ℙ K V)} :
    IsBlockingSet k B ↔
      ∀ S : Subspace K V, Module.finrank K S.submodule = k → ∃ p ∈ S, p ∈ B := by
  simp [IsBlockingSet, Set.Nonempty]

/-- Monotonicity of `IsBlockingSet` in the point set `B`. -/
theorem IsBlockingSet.mono {k : ℕ} {B B' : Set (ℙ K V)} (hB : IsBlockingSet k B)
    (hsub : B ⊆ B') : IsBlockingSet k B' := fun S hS ↦
  let ⟨p, hpS, hpB⟩ := hB S hS; ⟨p, hpS, hsub hpB⟩

/-- A `k`-blocking set is also a `k'`-blocking set for any `k ≤ k'` in finite dimensions. -/
theorem IsBlockingSet.of_le [FiniteDimensional K V] {k k' : ℕ} {B : Set (ℙ K V)}
    (hB : IsBlockingSet k B) (hkk' : k ≤ k') : IsBlockingSet k' B := by
  intro S hS
  obtain ⟨U, hUS, hUdim⟩ := exists_submodule_le_finrank_eq S.submodule (hS ▸ hkk')
  have hUsub : U.projectivization.submodule = U := Subspace.submodule.apply_symm_apply U
  obtain ⟨p, hpU, hpB⟩ := hB U.projectivization (by rw [hUsub, hUdim])
  have hproj : U.projectivization ≤ S := by
    rw [← Subspace.submodule.map_rel_iff, hUsub]; exact hUS
  exact ⟨p, hproj hpU, hpB⟩

/-- A `1`-blocking set is necessarily `Set.univ`. -/
theorem isBlockingSet_one_iff {B : Set (ℙ K V)} : IsBlockingSet 1 B ↔ B = Set.univ := by
  rw [isBlockingSet_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h p ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨q, hq, hqB⟩ := h (Subspace.span {p})
      (by rw [Subspace.submodule_span_singleton, p.finrank_submodule])
    have hspan_eq : Subspace.span {p} = p.submodule.projectivization :=
      Subspace.submodule.injective
        (by rw [Subspace.submodule_span_singleton, Subspace.submodule.apply_symm_apply])
    have hle : q.submodule ≤ p.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le p.submodule q).mp (hspan_eq ▸ hq)
    have hqp : q = p := submodule_injective (Submodule.eq_of_le_of_finrank_eq hle
      (q.finrank_submodule.trans p.finrank_submodule.symm))
    exact hqp ▸ hqB
  · have hne : S.submodule ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hS; omega
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨mk K v hv0, (Subspace.mem_submodule_iff S hv0).mp hvS, h _⟩

/-- Every projective subspace `T` with `Module.finrank K V < k + Module.finrank K T.submodule`
(in particular `Module.finrank K V - k + 1 ≤ Module.finrank K T.submodule` for `1 ≤ k`) is a
`k`-blocking set by Grassmann's codimension intersection theorem. -/
theorem isBlockingSet_subspace_of_le [FiniteDimensional K V] {k : ℕ} {T : Subspace K V}
    (hT : Module.finrank K V < k + Module.finrank K T.submodule) :
    IsBlockingSet k (T : Set (ℙ K V)) := fun _ hS ↦
  Subspace.nonempty_inter_of_finrank_lt_add (by omega)

/-- Semilinear projective equivalences preserve `IsBlockingSet`. -/
theorem IsBlockingSet.semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {k : ℕ} {B : Set (ℙ K V)}
    (hB : IsBlockingSet k B) :
    IsBlockingSet k (Projectivization.semilinearMapEquiv e '' B) := by
  intro S hS
  let S' : Subspace K V := Subspace.comap e.toLinearMap e.injective S
  have hS' : Module.finrank K S'.submodule = k := by
    rw [Subspace.submodule_comap]
    have hmap : S.submodule.comap e.toLinearMap = S.submodule.map e.symm.toLinearMap := by
      ext v; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
        fun ⟨w, hw, hwv⟩ ↦ by rw [← hwv, e.apply_symm_apply]; exact hw⟩
    rw [hmap]
    exact (finrank_semilinearEquiv_eq (e.symm.submoduleMap S.submodule)).symm.trans hS
  obtain ⟨p, hpS', hpB⟩ := hB S' hS'
  have hmem : Projectivization.semilinearMapEquiv e p ∈ S := by
    rw [semilinearMapEquiv_apply]
    exact (Subspace.mem_comap_iff e.toLinearMap e.injective S).mp hpS'
  exact ⟨Projectivization.semilinearMapEquiv e p, hmem, p, hpB, rfl⟩

/-- Semilinear projective equivalences preserve and reflect `IsBlockingSet`. -/
theorem isBlockingSet_semilinearMapEquiv_image_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {k : ℕ} {B : Set (ℙ K V)} :
    IsBlockingSet k (semilinearMapEquiv e '' B) ↔ IsBlockingSet k B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.semilinearMapEquiv e⟩
  have h' := h.semilinearMapEquiv e.symm
  have himg : semilinearMapEquiv e.symm '' (semilinearMapEquiv e '' B) = B := by
    rw [← Set.image_comp,
      show (semilinearMapEquiv e.symm ∘ semilinearMapEquiv e) = id from
        funext fun p ↦ (semilinearMapEquiv e).symm_apply_apply p, Set.image_id]
  rwa [himg] at h'

/-- Linear projective equivalences preserve and reflect `IsBlockingSet`. -/
theorem isBlockingSet_mapEquiv_image_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {k : ℕ} {B : Set (ℙ K V)} :
    IsBlockingSet k (mapEquiv e '' B) ↔ IsBlockingSet k B :=
  isBlockingSet_semilinearMapEquiv_image_iff e

end BlockingSet

section BoseBurton

variable {K : Type*} [Field K]

private lemma isBlockingSet_restrict_subspace {V : Type*} [AddCommGroup V] [Module K V]
    {k : ℕ} {B : Set (ℙ K V)} (hB : IsBlockingSet k B) (H : Subspace K V) :
    IsBlockingSet k ((map H.submodule.subtype H.submodule.subtype_injective) ⁻¹' B) := by
  intro S hS
  let S' : Subspace K V := Subspace.map H.submodule.subtype H.submodule.subtype_injective S
  obtain ⟨p, hpS', hpB⟩ :=
    hB S' (by rw [Subspace.submodule_map, Submodule.finrank_map_subtype_eq, hS])
  obtain ⟨q, hqS, rfl⟩ := (Subspace.mem_map_iff _ _ _).mp hpS'
  exact ⟨q, hqS, hpB⟩

private lemma ncard_preimage_subspace_eq_inter {V : Type*} [AddCommGroup V] [Module K V]
    (H : Subspace K V) (B : Set (ℙ K V)) :
    ((map H.submodule.subtype H.submodule.subtype_injective) ⁻¹' B).ncard =
      ((H : Set (ℙ K V)) ∩ B).ncard := by
  have himg : map H.submodule.subtype H.submodule.subtype_injective ''
      (map H.submodule.subtype H.submodule.subtype_injective ⁻¹' B) =
      (H : Set (ℙ K V)) ∩ B := by
    ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨q, hqB, rfl⟩
      refine ⟨?_, hqB⟩
      induction q using ind with | h v hv => rw [map_mk, ← Subspace.mem_submodule_iff H]; exact
          v.property
    · rintro ⟨hpH, hpB⟩; induction p using ind with | h v hv =>
      have hvH : v ∈ H.submodule := (Subspace.mem_submodule_iff H hv).mpr hpH
      exact ⟨mk K ⟨v, hvH⟩ (fun h ↦ hv (congrArg Subtype.val h)),
        by simpa [map_mk] using hpB, by simp [map_mk]⟩
  rw [← himg, Set.ncard_image_of_injective _
    (map_injective H.submodule.subtype H.submodule.subtype_injective)]

/-- **Bose–Burton Theorem (1966)**: Over a finite field `K` of order `q = Nat.card K`, every
`k`-blocking set `B ⊆ ℙ K V` in a finite-dimensional space `V` with `1 ≤ k ≤ Module.finrank K V`
has cardinality at least `qSum (Nat.card K) (Module.finrank K V - k + 1)`. -/
theorem bose_burton_card_le [Finite K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} {B : Set (ℙ K V)} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank K V) (hB : IsBlockingSet k B) :
    qSum (Nat.card K) (Module.finrank K V - k + 1) ≤ B.ncard := by
  suffices ∀ n : ℕ, ∀ {W : Type _} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {B : Set (ℙ K W)}, Module.finrank K W = n → k ≤ n → IsBlockingSet k B →
      qSum (Nat.card K) (n - k + 1) ≤ B.ncard from this _ rfl hkn hB
  intro n
  induction n with
  | zero => intro W _ _ _ B _ hkn _; omega
  | succ m ih =>
    intro W _ _ _ B hdim hkn hB
    classical
    have : Finite (ℙ K W) := finite_projectivization_of_finite
    have : Finite (Subspace K W) := finite_subspace_of_finite
    have hq : 1 < Nat.card K := Finite.one_lt_card
    by_cases hk_eq_one : k = 1
    · subst hk_eq_one; rw [isBlockingSet_one_iff.mp hB, ncard_univ_eq_qSum, hdim]; simp
    · by_cases hkm : m + 1 = k
      · obtain ⟨x, _, hxB⟩ := hB ⊤ (by rw [Subspace.submodule.map_top, finrank_top, hdim, hkm])
        have hpos : 0 < B.ncard := (Set.ncard_pos (Set.toFinite B)).mpr ⟨x, hxB⟩
        rw [hkm, Nat.sub_self, zero_add, qSum_one]; omega
      · have hkm_le : k ≤ m := by omega
        have hm1 : 1 ≤ m := by omega
        by_cases hBuniv : B = Set.univ
        · rw [hBuniv, ncard_univ_eq_qSum, hdim]
          exact (qSum_strictMono (by omega)).monotone (by omega)
        · obtain ⟨p₀, hp₀B⟩ : ∃ p₀ : ℙ K W, p₀ ∉ B := by
            by_contra hall; push Not at hall; exact hBuniv (Set.eq_univ_iff_forall.mpr hall)
          let ℋset : Set (Subspace K W) :=
            {H : Subspace K W | Subspace.span {p₀} ≤ H ∧ Module.finrank K H.submodule = m}
          let ℋ : Finset (Subspace K W) := (Set.toFinite ℋset).toFinset
          let Bf : Finset (ℙ K W) := (Set.toFinite B).toFinset
          have hℋ_card : ℋ.card = qSum (Nat.card K) m := by
            have h := ncard_hyperplanes_containing (Subspace.span {p₀}) (by omega)
            rw [hdim, Nat.add_sub_cancel, Subspace.submodule_span_singleton,
              p₀.finrank_submodule, Nat.add_sub_cancel] at h
            rwa [← Set.ncard_eq_toFinset_card ℋset (Set.toFinite _)]
          have hH_lower : ∀ H ∈ ℋ,
              qSum (Nat.card K) (m - k + 1) ≤ (Bf.filter (fun x ↦ x ∈ H)).card := by
            intro H hH
            have hind := ih (W := H.submodule) ((Set.Finite.mem_toFinset _).mp hH).2 hkm_le
              (isBlockingSet_restrict_subspace hB H)
            rw [ncard_preimage_subspace_eq_inter] at hind
            have hfilt : (Bf.filter (fun x ↦ x ∈ H)).card = ((H : Set (ℙ K W)) ∩ B).ncard := by
              rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; congr 1; ext x
              simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
                SetLike.mem_coe, Bf]; exact and_comm
            rwa [hfilt]
          have hx_count : ∀ x ∈ Bf,
              (ℋ.filter (fun H ↦ x ∈ H)).card = qSum (Nat.card K) (m - 1) := by
            intro x hx
            have hxp₀ : x ≠ p₀ := fun h ↦ hp₀B (h ▸ (Set.Finite.mem_toFinset _).mp hx)
            have h := ncard_hyperplanes_containing (joinLine p₀ x) (by omega)
            rw [hdim, Nat.add_sub_cancel,
              finrank_submodule_joinLine_eq_two_iff.mpr hxp₀.symm] at h
            have hset : (ℋ.filter (fun H ↦ x ∈ H)).card =
                {H : Subspace K W | joinLine p₀ x ≤ H ∧
                  Module.finrank K H.submodule = m}.ncard := by
              rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; congr 1; ext H
              simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ℋ, ℋset,
                joinLine_le_iff, Subspace.span_le_subspace_iff, Set.singleton_subset_iff]; tauto
            rw [hset, h, show m + 1 - 2 = m - 1 by omega]
          have hdouble :
              ∑ H ∈ ℋ, (Bf.filter (fun x ↦ x ∈ H)).card =
                ∑ x ∈ Bf, (ℋ.filter (fun H ↦ x ∈ H)).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          have hlow : ℋ.card * qSum (Nat.card K) (m - k + 1) ≤
              ∑ H ∈ ℋ, (Bf.filter (fun x ↦ x ∈ H)).card := by
            calc ℋ.card * qSum (Nat.card K) (m - k + 1)
                = ∑ _H ∈ ℋ, qSum (Nat.card K) (m - k + 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ H ∈ ℋ, (Bf.filter (fun x ↦ x ∈ H)).card := Finset.sum_le_sum hH_lower
          have hup : ∑ x ∈ Bf, (ℋ.filter (fun H ↦ x ∈ H)).card =
              Bf.card * qSum (Nat.card K) (m - 1) := by
            rw [Finset.sum_congr rfl hx_count, Finset.sum_const, smul_eq_mul]
          have hineq : qSum (Nat.card K) m * qSum (Nat.card K) (m - k + 1) ≤
              Bf.card * qSum (Nat.card K) (m - 1) := by
            rw [← hℋ_card, ← hup, ← hdouble]; exact hlow
          have hqSum_m : qSum (Nat.card K) m = Nat.card K * qSum (Nat.card K) (m - 1) + 1 := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm1
            rw [hr, Nat.add_sub_cancel, qSum_succ_eq_mul_add_one]
          have hpos_rhs : 0 < qSum (Nat.card K) (m - k + 1) := qSum_pos (by omega) (by omega)
          have hstrict : Nat.card K * qSum (Nat.card K) (m - k + 1) * qSum (Nat.card K) (m - 1) <
              Bf.card * qSum (Nat.card K) (m - 1) := by
            have h1 : (Nat.card K * qSum (Nat.card K) (m - 1) + 1) *
                qSum (Nat.card K) (m - k + 1) ≤ Bf.card * qSum (Nat.card K) (m - 1) := by
              rwa [← hqSum_m]
            nlinarith
          have hBf_gt : Nat.card K * qSum (Nat.card K) (m - k + 1) < Bf.card :=
            lt_of_mul_lt_mul_right hstrict (Nat.zero_le _)
          have hgoal_eq : qSum (Nat.card K) (m + 1 - k + 1) =
              Nat.card K * qSum (Nat.card K) (m - k + 1) + 1 := by
            rw [show m + 1 - k + 1 = (m - k + 1) + 1 by omega, qSum_succ_eq_mul_add_one]
          have hBcard : B.ncard = Bf.card := Set.ncard_eq_toFinset_card B (Set.toFinite B)
          omega

/-- Contrapositive form of the **Bose–Burton Theorem**: if `B ⊆ ℙ K V` has strictly fewer than
`qSum (Nat.card K) (Module.finrank K V - k + 1)` points (`1 ≤ k ≤ Module.finrank K V`), then there
exists a projective subspace `S : Subspace K V` of vector dimension `k` disjoint from `B`. -/
theorem exists_disjoint_subspace_of_ncard_lt_qSum [Finite K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {k : ℕ} {B : Set (ℙ K V)} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank K V)
    (hcard : B.ncard < qSum (Nat.card K) (Module.finrank K V - k + 1)) :
    ∃ S : Subspace K V, Module.finrank K S.submodule = k ∧ Disjoint (S : Set (ℙ K V)) B := by
  by_contra h; push Not at h
  have hB : IsBlockingSet k B := fun S hS ↦ Set.ne_empty_iff_nonempty.mp
    fun hempty ↦ h S hS (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  exact (not_le_of_gt hcard) (bose_burton_card_le hk1 hkn hB)

end BoseBurton

/-! ### Tangent Lines and Spanning Tangent-Line Criteria -/

section TangentLines

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- A projective subspace `L : Subspace K V` is a *tangent line* to `B ⊆ ℙ K V` at `p : ℙ K V` if
`L` is a projective line (`Module.finrank K L.submodule = 2`) meeting `B` solely at `{p}`. -/
def IsTangentLineAt (L : Subspace K V) (B : Set (ℙ K V)) (p : ℙ K V) : Prop :=
  Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ B = {p}

/-- Definitional unfolding of `Projectivization.IsTangentLineAt`. -/
theorem isTangentLineAt_def (L : Subspace K V) (B : Set (ℙ K V)) (p : ℙ K V) :
    IsTangentLineAt L B p ↔ Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ B = {p} :=
  Iff.rfl

@[simp, grind =] theorem isTangentLineAt_iff {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V} :
    IsTangentLineAt L B p ↔ Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ B = {p} :=
  Iff.rfl

/-- A projective subspace `L` is a *tangent line* to `B` if it is tangent to `B` at some point. -/
def IsTangentLineTo (L : Subspace K V) (B : Set (ℙ K V)) : Prop :=
  ∃ p, IsTangentLineAt L B p

/-- Definitional unfolding of `Projectivization.IsTangentLineTo`. -/
theorem isTangentLineTo_def (L : Subspace K V) (B : Set (ℙ K V)) :
    IsTangentLineTo L B ↔ ∃ p, IsTangentLineAt L B p := Iff.rfl

@[simp, grind =] theorem isTangentLineTo_iff {L : Subspace K V} {B : Set (ℙ K V)} :
    IsTangentLineTo L B ↔ ∃ p, IsTangentLineAt L B p := Iff.rfl

/-- If `IsTangentLineAt L B p`, then `p ∈ L`, `p ∈ B`, and `L ∈ linePencil p`. -/
theorem IsTangentLineAt.mem_linePencil {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsTangentLineAt L B p) : L ∈ linePencil p :=
  ⟨(h.2 ▸ Set.mem_singleton p).1, h.1⟩

/-- If `IsTangentLineAt L B p`, then `p ∈ B`. -/
theorem IsTangentLineAt.mem_set {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsTangentLineAt L B p) : p ∈ B :=
  (h.2 ▸ Set.mem_singleton p).2

/-- A line `L ∈ linePencil p` through `p ∈ B` is tangent to `B` at `p` iff `(L ∩ B) \ {p} = ∅`. -/
theorem isTangentLineAt_iff_inter_diff_eq_empty {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (hL : L ∈ linePencil p) (hp : p ∈ B) :
    IsTangentLineAt L B p ↔ ((L : Set (ℙ K V)) ∩ B) \ {p} = ∅ := by
  rw [isTangentLineAt_iff]
  refine ⟨fun h ↦ by rw [h.2, Set.sdiff_self], fun h ↦ ⟨hL.2, ?_⟩⟩
  ext q; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ ⟨hL.1, hp⟩⟩
  by_contra hqp
  have : q ∈ ((L : Set (ℙ K V)) ∩ B) \ {p} := ⟨hq, hqp⟩
  rwa [h] at this

/-- Semilinear projective equivalences preserve and reflect `IsTangentLineAt`. -/
theorem isTangentLineAt_semilinearMapEquiv_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W)
    {M : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V} :
    IsTangentLineAt (Subspace.map e.toLinearMap e.injective M)
      (semilinearMapEquiv e '' B) (semilinearMapEquiv e p) ↔ IsTangentLineAt M B p := by
  have hdim : Module.finrank L (Subspace.map e.toLinearMap e.injective M).submodule =
      Module.finrank K M.submodule := by
    rw [Subspace.submodule_map]
    exact (finrank_semilinearEquiv_eq (e.submoduleMap M.submodule)).symm
  have hcoe : (Subspace.map e.toLinearMap e.injective M : Set (ℙ L W)) =
      semilinearMapEquiv e '' (M : Set (ℙ K V)) := by rw [Subspace.coe_map]; rfl
  have hinter : ((Subspace.map e.toLinearMap e.injective M : Set (ℙ L W)) ∩
      (semilinearMapEquiv e '' B)) = semilinearMapEquiv e '' ((M : Set (ℙ K V)) ∩ B) := by
    rw [hcoe, ← Set.image_inter (semilinearMapEquiv e).injective]
  rw [isTangentLineAt_iff, isTangentLineAt_iff, hdim, hinter, ← Set.image_singleton,
    (semilinearMapEquiv e).injective.image_injective.eq_iff]

/-- Linear projective equivalences preserve and reflect `IsTangentLineAt`. -/
theorem isTangentLineAt_mapEquiv_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {M : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V} :
    IsTangentLineAt (Subspace.map e.toLinearMap e.injective M)
      (mapEquiv e '' B) (mapEquiv e p) ↔ IsTangentLineAt M B p :=
  isTangentLineAt_semilinearMapEquiv_iff e

end TangentLines

section TangentSpanning

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If the number of tangent lines to `B` at `p ∈ B` strictly exceeds
`qSum (Nat.card K) (Module.finrank K V - 2)`, then no proper projective subspace `S < ⊤` contains
every tangent line to `B` at `p`. -/
theorem not_forall_tangentLine_le_of_lt_top {B : Set (ℙ K V)} {p : ℙ K V}
    (hn : 2 ≤ Module.finrank K V)
    (htang : qSum (Nat.card K) (Module.finrank K V - 2) <
      {L ∈ linePencil p | IsTangentLineAt L B p}.ncard)
    {S : Subspace K V} (hS : S < ⊤) :
    ∃ L ∈ linePencil p, IsTangentLineAt L B p ∧ ¬ L ≤ S := by
  have : Finite (Subspace K V) := finite_subspace_of_finite
  by_contra h; push Not at h
  have hle_card : {L ∈ linePencil p | IsTangentLineAt L B p}.ncard ≤
      {L ∈ linePencil p | L ≤ S}.ncard :=
    Set.ncard_le_ncard (fun L hL ↦ ⟨hL.1, h L hL.1 hL.2⟩) (Set.toFinite _)
  have hSdim : Module.finrank K S.submodule ≤ Module.finrank K V - 1 := by
    have hlt : S.submodule < ⊤ := by
      rw [← Subspace.submodule.map_top]; exact Subspace.submodule.strictMono hS
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top] at hfin; omega
  by_cases hpS : p ∈ S
  · rw [ncard_linePencil_le_subspace hpS] at hle_card
    have hmono : qSum (Nat.card K) (Module.finrank K S.submodule - 1) ≤
        qSum (Nat.card K) (Module.finrank K V - 2) :=
      (qSum_strictMono (Nat.one_le_of_lt Finite.one_lt_card)).monotone (by omega)
    omega
  · have hempty : {L ∈ linePencil p | L ≤ S} = ∅ := by
      ext L; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hLp hLS ↦ hpS (hLS hLp.1)
    rw [hempty, Set.ncard_empty] at hle_card; omega

/-- In particular, if more than `qSum (Nat.card K) (Module.finrank K V - 2)` lines through `p` are
tangent to `B` at `p`, then the tangent lines at `p` are not contained in any hyperplane. -/
theorem not_forall_tangentLine_le_hyperplane {B : Set (ℙ K V)} {p : ℙ K V}
    (hn : 2 ≤ Module.finrank K V)
    (htang : qSum (Nat.card K) (Module.finrank K V - 2) <
      {L ∈ linePencil p | IsTangentLineAt L B p}.ncard)
    {H : Subspace K V} (hH : Module.finrank K H.submodule = Module.finrank K V - 1) :
    ∃ L ∈ linePencil p, IsTangentLineAt L B p ∧ ¬ L ≤ H :=
  not_forall_tangentLine_le_of_lt_top hn htang <| lt_of_le_of_ne le_top fun htop ↦ by
    rw [htop, Subspace.submodule.map_top, finrank_top] at hH; omega

/-- **Spanning tangent-line theorem**: if `2 ≤ Module.finrank K V` and strictly more than
`qSum (Nat.card K) (Module.finrank K V - 2)` lines through `p` are tangent to `B` at `p`, then
there exist `Module.finrank K V - 1` tangent lines `L : Fin (Module.finrank K V - 1) → Subspace K V`
to `B` at `p` whose supremum `⨆ i, L i` equals `⊤`. -/
theorem exists_tangentLines_span_eq_top {B : Set (ℙ K V)} {p : ℙ K V}
    (hn : 2 ≤ Module.finrank K V)
    (htang : qSum (Nat.card K) (Module.finrank K V - 2) <
      {L ∈ linePencil p | IsTangentLineAt L B p}.ncard) :
    ∃ L : Fin (Module.finrank K V - 1) → Subspace K V,
      (∀ i, IsTangentLineAt (L i) B p) ∧ ⨆ i, L i = ⊤ := by
  have hbuild : ∀ k : ℕ, k ≤ Module.finrank K V - 1 →
      ∃ L : Fin k → Subspace K V,
        (∀ i, IsTangentLineAt (L i) B p) ∧
          Module.finrank K ((Subspace.span {p} ⊔ ⨆ i, L i).submodule) = k + 1 := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
      have hbot : (⨆ i : Fin 0, (Fin.elim0 i : Subspace K V)) = ⊥ :=
        eq_bot_iff.mpr (iSup_le fun i ↦ i.elim0)
      rw [hbot, sup_bot_eq, Subspace.submodule_span_singleton, p.finrank_submodule]
    | succ k ih =>
      intro hk; obtain ⟨L, hLtang, hLdim⟩ := ih (by omega)
      set S : Subspace K V := Subspace.span {p} ⊔ ⨆ i, L i
      have hSlt : S < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
        rw [htop, Subspace.submodule.map_top, finrank_top] at hLdim; omega
      obtain ⟨M, hMp, hMtang, hMnle⟩ := not_forall_tangentLine_le_of_lt_top hn htang hSlt
      let L' : Fin (k + 1) → Subspace K V := Fin.snoc (α := fun _ ↦ Subspace K V) L M
      refine ⟨L', fun i ↦ Fin.lastCases (by simpa [L'] using hMtang)
        (fun j ↦ by simpa [L', Fin.snoc_castSucc] using hLtang j) i, ?_⟩
      have hiSup_snoc : (⨆ i, L' i) = (⨆ i, L i) ⊔ M := le_antisymm
        (iSup_le fun i ↦ Fin.lastCases (by simp [L'])
          (fun j ↦ by simp only [L', Fin.snoc_castSucc]; exact le_sup_of_le_left (le_iSup L j)) i)
        (sup_le (iSup_le fun j ↦ le_iSup_of_le j.castSucc (by simp [L']))
          (le_iSup_of_le (Fin.last k) (by simp [L'])))
      have hsup_eq : Subspace.span {p} ⊔ ⨆ i, L' i = S ⊔ M := by rw [hiSup_snoc, ← sup_assoc]
      rw [hsup_eq]
      have hpS : p ∈ S :=
        (le_sup_left : Subspace.span {p} ≤ S) (Subspace.subset_span {p} (Set.mem_singleton p))
      have hpSM : Subspace.span {p} ≤ S ⊓ M := by
        rw [← Subspace.submodule.map_rel_iff, Subspace.submodule_inf]
        exact le_inf (Subspace.submodule.monotone
            (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hpS)))
          (Subspace.submodule.monotone
            (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hMp.1)))
      have hSM_lt : (S ⊓ M).submodule < M.submodule := by
        rw [Subspace.submodule_inf]
        refine lt_of_le_of_ne inf_le_right fun heq ↦ hMnle ?_
        rw [← Subspace.submodule.map_rel_iff]; exact inf_eq_right.mp heq
      have hinf_ge : 1 ≤ Module.finrank K (S ⊓ M).submodule := by
        have h := Submodule.finrank_mono (Subspace.submodule.monotone hpSM)
        rwa [Subspace.submodule_span_singleton, p.finrank_submodule] at h
      have hinf_lt : Module.finrank K (S ⊓ M).submodule < 2 := by
        have h := Submodule.finrank_lt_finrank_of_lt hSM_lt; rwa [hMp.2] at h
      have hgrass := Subspace.finrank_sup_add_finrank_inf_eq S M
      rw [hLdim, hMp.2] at hgrass; omega
  obtain ⟨L, hLtang, hLdim⟩ := hbuild (Module.finrank K V - 1) le_rfl
  refine ⟨L, hLtang, ?_⟩
  let i₀ : Fin (Module.finrank K V - 1) := ⟨0, by omega⟩
  have hp_le : Subspace.span {p} ≤ ⨆ i, L i :=
    (Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr (hLtang i₀).mem_linePencil.1)).trans (le_iSup L i₀)
  rw [sup_eq_right.mpr hp_le] at hLdim
  apply Subspace.submodule.injective; rw [Subspace.submodule.map_top]
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Secant-multiplicity counting bound**: if `p ∈ B`, every non-tangent line `L ∈ linePencil p`
contains at least `t` points of `B \ {p}`, and
`B.ncard - 1 < t * (qSum q (n - 1) - qSum q (n - 2))` (where `q = Nat.card K` and
`n = Module.finrank K V ≥ 2`), then strictly more than `qSum q (n - 2)` lines through `p` are
tangent to `B` at `p`. -/
theorem ncard_tangentLines_gt_of_secant_bound {B : Set (ℙ K V)} {p : ℙ K V} {t : ℕ}
    (hp : p ∈ B) (hn : 2 ≤ Module.finrank K V)
    (hsec : ∀ L ∈ linePencil p, ¬ IsTangentLineAt L B p →
      t ≤ (((L : Set (ℙ K V)) ∩ B) \ {p}).ncard)
    (hcard : B.ncard - 1 <
      t * (qSum (Nat.card K) (Module.finrank K V - 1) -
        qSum (Nat.card K) (Module.finrank K V - 2))) :
    qSum (Nat.card K) (Module.finrank K V - 2) <
      {L ∈ linePencil p | IsTangentLineAt L B p}.ncard := by
  classical
  have : Finite (ℙ K V) := finite_projectivization_of_finite
  have : Finite (Subspace K V) := finite_subspace_of_finite
  let Tset : Set (Subspace K V) := {L ∈ linePencil p | IsTangentLineAt L B p}
  let Sset : Set (Subspace K V) := {L ∈ linePencil p | ¬ IsTangentLineAt L B p}
  let T : Finset (Subspace K V) := (Set.toFinite Tset).toFinset
  let S : Finset (Subspace K V) := (Set.toFinite Sset).toFinset
  let g : Subspace K V → Finset (ℙ K V) :=
    fun L ↦ (Set.toFinite (((L : Set (ℙ K V)) ∩ B) \ {p})).toFinset
  have hdisj_TS : Disjoint T S := Finset.disjoint_left.mpr fun L hT hS ↦
    ((Set.Finite.mem_toFinset _).mp hS).2 ((Set.Finite.mem_toFinset _).mp hT).2
  have hunion_TS : T ∪ S = (Set.toFinite (linePencil p)).toFinset := by
    ext L; simp only [Finset.mem_union, Set.Finite.mem_toFinset, T, S, Tset, Sset,
      Set.mem_ofPred_eq]; tauto
  have hsum_TS : T.card + S.card = qSum (Nat.card K) (Module.finrank K V - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj_TS, hunion_TS,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_linePencil]
  have hdisj_S : (S : Set (Subspace K V)).PairwiseDisjoint g := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (g L₁) (g L₂); rw [Finset.disjoint_left]; intro x hx₁ hx₂
    have h1 := (Set.Finite.mem_toFinset _).mp hx₁; have h2 := (Set.Finite.mem_toFinset _).mp hx₂
    exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint p
      ((Set.Finite.mem_toFinset _).mp hL₁).1 ((Set.Finite.mem_toFinset _).mp hL₂).1 hne)
      ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
  have hsub_B : S.biUnion g ⊆ (Set.toFinite (B \ {p})).toFinset := by
    intro x hx; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, g] at hx ⊢
    rcases hx with ⟨_, _, ⟨_, hxB⟩, hxp⟩; exact ⟨hxB, hxp⟩
  have hS_mul_le : S.card * t ≤ B.ncard - 1 := by
    have h1 : S.card * t ≤ ∑ L ∈ S, (g L).card := by
      calc S.card * t = ∑ _L ∈ S, t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ L ∈ S, (g L).card := Finset.sum_le_sum fun L hL ↦ by
          have hLS : L ∈ Sset := (Set.Finite.mem_toFinset _).mp hL
          rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact hsec L hLS.1 hLS.2
    have h2 : ∑ L ∈ S, (g L).card ≤ ((Set.toFinite (B \ {p})).toFinset).card := by
      rw [← Finset.card_biUnion hdisj_S]; exact Finset.card_le_card hsub_B
    have h3 : ((Set.toFinite (B \ {p})).toFinset).card = B.ncard - 1 := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp), Set.ncard_singleton]
    omega
  have hqmono : qSum (Nat.card K) (Module.finrank K V - 2) ≤
      qSum (Nat.card K) (Module.finrank K V - 1) :=
    (qSum_strictMono (Nat.one_le_of_lt Finite.one_lt_card)).monotone (by omega)
  have hT_eq : Tset.ncard = T.card := Set.ncard_eq_toFinset_card Tset (Set.toFinite _)
  change qSum (Nat.card K) (Module.finrank K V - 2) < Tset.ncard
  rw [hT_eq]
  by_contra hle; push Not at hle
  have hS_ge : qSum (Nat.card K) (Module.finrank K V - 1) -
      qSum (Nat.card K) (Module.finrank K V - 2) ≤ S.card := by omega
  have hmul : t * (qSum (Nat.card K) (Module.finrank K V - 1) -
      qSum (Nat.card K) (Module.finrank K V - 2)) ≤ S.card * t := by
    rw [mul_comm]; exact Nat.mul_le_mul_right t hS_ge
  omega

/-- Combined secant-bound spanning criterion: under the hypotheses of
`ncard_tangentLines_gt_of_secant_bound`, there exist `Module.finrank K V - 1` tangent lines to `B`
at `p` whose supremum is `⊤`. -/
theorem exists_tangentLines_span_eq_top_of_secant_bound {B : Set (ℙ K V)} {p : ℙ K V} {t : ℕ}
    (hp : p ∈ B) (hn : 2 ≤ Module.finrank K V)
    (hsec : ∀ L ∈ linePencil p, ¬ IsTangentLineAt L B p →
      t ≤ (((L : Set (ℙ K V)) ∩ B) \ {p}).ncard)
    (hcard : B.ncard - 1 <
      t * (qSum (Nat.card K) (Module.finrank K V - 1) -
        qSum (Nat.card K) (Module.finrank K V - 2))) :
    ∃ L : Fin (Module.finrank K V - 1) → Subspace K V,
      (∀ i, IsTangentLineAt (L i) B p) ∧ ⨆ i, L i = ⊤ :=
  exists_tangentLines_span_eq_top hn (ncard_tangentLines_gt_of_secant_bound hp hn hsec hcard)

end TangentSpanning

/-! ### Concrete Non-Vacuity Witnesses in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` -/

section ConcreteWitnesses

private lemma stdF2_ne_zero (i : Fin 3) : (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 := by
  intro h; have hi := congr_fun h i; simp at hi

private def stdF2Point (i : Fin 3) : ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  mk (ZMod 2) (Pi.single i 1) (stdF2_ne_zero i)

private lemma stdF2Point_ne_of_ne {i j : Fin 3} (hij : i ≠ j) :
    stdF2Point i ≠ stdF2Point j := by
  dsimp only [stdF2Point]; intro heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 2) _ _ _ _).mp heq
  have hi := congr_fun hc i; simp [Pi.single_eq_of_ne hij] at hi

private lemma stdF2Point_notMem_joinLine {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) :
    stdF2Point k ∉ joinLine (stdF2Point i) (stdF2Point j) := by
  intro hk; dsimp only [stdF2Point] at hk
  rw [← Subspace.mem_submodule_iff _ (stdF2_ne_zero k), submodule_joinLine, submodule_mk,
    submodule_mk, Submodule.mem_sup] at hk
  obtain ⟨u, hu, v, hv, huv⟩ := hk
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h := congr_fun huv k
  simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm] at h

/-- Positive and negative witnesses for `IsBlockingSet` in the Fano plane
`ℙ (ZMod 2) (Fin 3 → ZMod 2)`: a projective line (`finrank = 2`) is a `2`-blocking set, while a
single point (`finrank = 1`) is not a `2`-blocking set (it misses the opposite coordinate line). -/
theorem exists_isBlockingSet_and_not_fin_three_zmod_two :
    ∃ B₁ B₀ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsBlockingSet 2 B₁ ∧ ¬ IsBlockingSet 2 B₀ := by
  let L₀₁ : Subspace (ZMod 2) (Fin 3 → ZMod 2) := joinLine (stdF2Point 0) (stdF2Point 1)
  let L₁₂ : Subspace (ZMod 2) (Fin 3 → ZMod 2) := joinLine (stdF2Point 1) (stdF2Point 2)
  have hL₀₁ : Module.finrank (ZMod 2) L₀₁.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (stdF2Point_ne_of_ne (by decide))
  have hL₁₂ : Module.finrank (ZMod 2) L₁₂.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (stdF2Point_ne_of_ne (by decide))
  refine ⟨(L₀₁ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))), {stdF2Point 0}, ?_, ?_⟩
  · apply isBlockingSet_subspace_of_le
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hL₀₁]; omega
  · intro hblk
    obtain ⟨p, hpL, hpp₀⟩ := (isBlockingSet_iff.mp hblk) L₁₂ hL₁₂
    rw [Set.mem_singleton_iff] at hpp₀; subst hpp₀
    exact stdF2Point_notMem_joinLine (by decide) (by decide) hpL

/-- Positive and negative witnesses for `IsTangentLineAt` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`: for the
two-point set `B = {[e₀], [e₁]}`, the line `e₀ ∨ e₂` is tangent to `B` at `[e₀]`, whereas the
secant line `e₀ ∨ e₁` is not tangent to `B` at `[e₀]`. -/
theorem exists_isTangentLineAt_and_not_fin_three_zmod_two :
    ∃ (L₁ L₀ : Subspace (ZMod 2) (Fin 3 → ZMod 2))
      (B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) (p : ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsTangentLineAt L₁ B p ∧ ¬ IsTangentLineAt L₀ B p := by
  let L₀₂ : Subspace (ZMod 2) (Fin 3 → ZMod 2) := joinLine (stdF2Point 0) (stdF2Point 2)
  let L₀₁ : Subspace (ZMod 2) (Fin 3 → ZMod 2) := joinLine (stdF2Point 0) (stdF2Point 1)
  let B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {stdF2Point 0, stdF2Point 1}
  have hL₀₂ : Module.finrank (ZMod 2) L₀₂.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (stdF2Point_ne_of_ne (by decide))
  refine ⟨L₀₂, L₀₁, B, stdF2Point 0, ⟨hL₀₂, ?_⟩, ?_⟩
  · ext q; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, B]
    refine ⟨?_, by rintro rfl; exact ⟨mem_joinLine_left _ _, Or.inl rfl⟩⟩
    rintro ⟨hqL, rfl | rfl⟩
    · rfl
    · exact absurd hqL (stdF2Point_notMem_joinLine (by decide) (by decide))
  · intro htang
    have h1 : stdF2Point 1 ∈ (L₀₁ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∩ B :=
      ⟨mem_joinLine_right _ _, Or.inr rfl⟩
    rw [htang.2, Set.mem_singleton_iff] at h1; exact stdF2Point_ne_of_ne (by decide) h1

end ConcreteWitnesses

end Projectivization
