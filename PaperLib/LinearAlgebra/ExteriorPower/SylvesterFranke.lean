module

public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.LinearAlgebra.Matrix.Compound

import PaperLib.LinearAlgebra.Determinant.Compound
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Infinitesimal Traces, the Sylvester–Franke Theorem, and Kernels of Exterior Maps

Let `R` be a commutative ring and `M` an `R`-module. An endomorphism `f : M →ₗ[R] M` acts on the
`d`-th exterior power `⋀[R]^d M` in two complementary ways: infinitesimally as the Lie derivation
representation `exteriorPower.lieMap d f`, and multiplicatively as the functorial exterior map
`exteriorPower.map d f` (represented in standard coordinates by the compound matrix
`Matrix.compound A d`).

This file establishes three characteristic-free results over arbitrary commutative rings:
1. **Infinitesimal trace formula**: for a module `M` equipped with a finite basis `b` indexed by
   `I` and `1 ≤ d ≤ Fintype.card I`, `LinearMap.trace R (⋀[R]^d M) (exteriorPower.lieMap d f)`
   equals `((Fintype.card I - 1).choose (d - 1)) • LinearMap.trace R M f` (and `(n.choose d) •
   LinearMap.trace R M f` in degree `d + 1` on `Fin (n + 1)`), while in degree `0` and above the
   basis cardinality (`Fintype.card I < d`) the trace vanishes.
2. **Sylvester–Franke theorem**: for `1 ≤ k ≤ n`, `A : Matrix (Fin n) (Fin n) R`, and any
   endomorphism `f : M →ₗ[R] M` on a module with a finite basis `b` (`1 ≤ k ≤ Fintype.card I`),
   `(Matrix.compound A k).det = A.det ^ ((n - 1).choose (k - 1))` and
   `LinearMap.det (exteriorPower.map k f) =
   LinearMap.det f ^ ((Fintype.card I - 1).choose (k - 1))`, alongside degree-zero determinant `1`
   and above-rank vanishing-power determinant `1` for `n < k` / `Fintype.card I < k`.
3. **Kernel of the degree-`k` exterior power action**: when `b : Module.Basis ι R M` satisfies
   `(k + 1 : ℕ) ≤ ENat.card ι` with `1 ≤ k`, an automorphism `f : M ≃ₗ[R] M` (or linear map
   `f : M →ₗ[R] M`) satisfies `exteriorPower.map k f = LinearMap.id` if and only if
   `f = c • LinearMap.id` for some scalar `c : R` with `c ^ k = 1`, together with sharpness at
   rank `k = 2` over `ℤ` and a non-`±1` cube-root-of-unity witness at `k = 3` over `ZMod 7`.

## Main declarations

* `exteriorPower.lieMap_zero`, `exteriorPower.trace_lieMap_zero`: vanishing of the degree-zero
  infinitesimal exterior derivation action and its trace.
* `Module.Basis.trace_exteriorPower_lieMap_succ`, `Module.Basis.trace_exteriorPower_lieMap`,
  `Module.Basis.trace_exteriorPower_lieMap_of_lt`: trace of `exteriorPower.lieMap` on a module with
  a finite basis `b` and above-rank vanishing when `Fintype.card I < d`.
* `Matrix.det_compound_eq_det_exteriorPower_map`: equality between `(A.compound k).det` and
  `LinearMap.det (exteriorPower.map k A.toLin')`.
* `exteriorPower.det_map_zero`, `Matrix.det_compound_of_lt`,
  `Module.Basis.det_exteriorPower_map_of_lt`: boundary determinant formulas at `k = 0` and above
  the basis cardinality (`n < k`), complementing `Matrix.compound_map` from
  `TauCeti.LinearAlgebra.Matrix.Compound` and `Matrix.det_compound_zero`, `Matrix.det_compound`,
  and `Module.Basis.det_exteriorPower_map` from `PaperLib.LinearAlgebra.Determinant.Compound`.
* `Module.Basis.exteriorPower_map_linearMap_eq_id_iff_of_lt`,
  `Module.Basis.exteriorPower_map_eq_id_iff_of_lt`: characterization of the kernel of
  `exteriorPower.map k` for arbitrary `k ≥ 1` when `(k + 1 : ℕ) ≤ ENat.card ι`.
* `Module.Basis.exteriorPower_map_top_eq_id_of_det_eq_one`,
  `exteriorPower.exists_map_two_eq_id_not_smul_id_fin_two`,
  `exteriorPower.exists_map_three_eq_id_ne_id_ne_neg_id_zmod_seven`: rank-bound sharpness and
  nontrivial root-of-unity witnesses.
-/

@[expose] public section

open scoped Matrix

/-! ### Subset-incidence sum identity -/

section Combinatorial

private lemma sum_powersetCard_sum_mem {I α : Type*} [Fintype I]
    [AddCommMonoid α] (a : I → α) {d : ℕ} (hd : 1 ≤ d) :
    (∑ s : Set.powersetCard I d, ∑ i ∈ (s : Finset I), a i) =
      ∑ i : I, ((Fintype.card I - 1).choose (d - 1)) • a i := by
  classical
  have hcomm :
      (∑ s : Set.powersetCard I d, ∑ i ∈ (s : Finset I), a i) =
        ∑ i : I, ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard I d ↦ i ∈ (s : Finset I)),
          a i := by
    have hrew (s : Set.powersetCard I d) :
        ∑ i ∈ (s : Finset I), a i = ∑ i : I, if i ∈ (s : Finset I) then a i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [hcomm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const]
  congr 1
  have hcard_erase : (Finset.univ.erase i).card = Fintype.card I - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  rw [← hcard_erase, ← Finset.card_powersetCard (d - 1) (Finset.univ.erase i)]
  refine Finset.card_bij
    (fun s _ ↦ (s : Finset I).erase i)
    (fun s hs ↦ ?_)
    (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
    (fun t ht ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem hs, s.property]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    apply Subtype.ext
    rw [← Finset.insert_erase hs₁, ← Finset.insert_erase hs₂, h]
  · rw [Finset.mem_powersetCard] at ht
    have hi_not : i ∉ t := fun hit ↦ (Finset.notMem_erase i Finset.univ) (ht.1 hit)
    have hcard_ins : (insert i t).card = d := by
      rw [Finset.card_insert_of_notMem hi_not, ht.2]
      omega
    refine ⟨⟨insert i t, hcard_ins⟩, ?_, Finset.erase_insert hi_not⟩
    simp

end Combinatorial

/-! ### Trace of the infinitesimal exterior derivation action -/

section TraceLieMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- In degree zero, the infinitesimal exterior derivation action `exteriorPower.lieMap 0 f`
vanishes identically. -/
@[simp]
theorem exteriorPower.lieMap_zero (f : Module.End R M) :
    exteriorPower.lieMap 0 f = 0 :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by simp)

/-- In degree zero, the trace of the infinitesimal exterior derivation action
`exteriorPower.lieMap 0 f` is zero. -/
theorem exteriorPower.trace_lieMap_zero (f : Module.End R M) :
    LinearMap.trace R (⋀[R]^0 M) (exteriorPower.lieMap 0 f) = 0 := by
  simp

private lemma trace_exteriorPower_lieMap_aux {I : Type*} [Fintype I]
    (b : Module.Basis I R M) (f : Module.End R M) {d : ℕ} (hd : 1 ≤ d) :
    LinearMap.trace R (⋀[R]^d M) (exteriorPower.lieMap d f) =
      (Fintype.card I - 1).choose (d - 1) • LinearMap.trace R M f := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower d), Matrix.trace]
  have hdiag (s : Set.powersetCard I d) :
      Matrix.diag (LinearMap.toMatrix (b.exteriorPower d) (b.exteriorPower d)
        (exteriorPower.lieMap d f)) s =
        ∑ i ∈ (s : Finset I), LinearMap.toMatrix b b f i i := by
    set e := Set.powersetCard.ofFinEmbEquiv.symm s
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.lieMap_apply_ιMulti,
      map_sum,
      ← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s (fun i ↦ LinearMap.toMatrix b b f i i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((b.exteriorPower d).coord s)
        (exteriorPower.ιMulti R d (Function.update (b ∘ e) r (f (b (e r))))) =
      LinearMap.toMatrix b b f (e r) (e r)
    have hexp :
        exteriorPower.ιMulti R d (Function.update (b ∘ e) r (f (b (e r)))) =
          ∑ j : I, (b.repr (f (b (e r))) j) •
            exteriorPower.ιMulti R d (Function.update (b ∘ e) r (b j)) := by
      conv_lhs => rw [← b.sum_repr (f (b (e r)))]
      rw [AlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AlternatingMap.map_update_smul]
    rw [hexp, map_sum, Fintype.sum_eq_single (e r)]
    · have hself : Function.update (b ∘ e) r (b (e r)) = b ∘ e :=
        Function.update_eq_self r (b ∘ e)
      rw [hself, map_smul, ← exteriorPower.ιMulti_family,
        ← exteriorPower.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, LinearMap.toMatrix_apply]
    · intro j hje
      rw [map_smul]
      by_cases hjs : j ∈ (s : Finset I)
      · obtain ⟨r', hr'⟩ : ∃ r' : Fin d, e r' = j := by
          rwa [← Set.mem_range, Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        have hrr' : r ≠ r' := fun h ↦ hje (hr' ▸ congrArg e h).symm
        have hzero : exteriorPower.ιMulti R d (Function.update (b ∘ e) r (b j)) = 0 := by
          rw [← hr']
          exact AlternatingMap.map_update_self (exteriorPower.ιMulti R d) (b ∘ e) hrr'
        rw [hzero, map_zero, smul_zero]
      · rw [Module.Basis.coord_apply, exteriorPower.basis_repr_apply,
          exteriorPower.ιMultiDual_apply_ιMulti]
        have hrow_zero :
            (Matrix.of fun p q : Fin d ↦
              (b.coord (e q)) (Function.update (b ∘ e) r (b j) p)).det = 0 := by
          refine Matrix.det_eq_zero_of_row_eq_zero r fun q ↦ ?_
          rw [Matrix.of_apply, Function.update_self, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne]
          intro hjeq
          apply hjs
          rw [← hjeq, Set.powersetCard.mem_coe_iff,
            ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
          exact ⟨q, rfl⟩
        rw [hrow_zero, smul_zero]
  simp_rw [hdiag]
  rw [sum_powersetCard_sum_mem (fun i ↦ LinearMap.toMatrix b b f i i) hd, ← Finset.smul_sum,
    LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  rfl

/-- **Trace of the infinitesimal exterior derivation action in positive degree `d + 1`** on a
module with basis `b : Module.Basis (Fin (n + 1)) R M`: the trace of
`exteriorPower.lieMap (d + 1) f` on `⋀[R]^(d + 1) M` equals `(n.choose d) • LinearMap.trace R M f`.
-/
theorem Module.Basis.trace_exteriorPower_lieMap_succ {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R M) (f : Module.End R M) (d : ℕ) :
    LinearMap.trace R (⋀[R]^(d + 1) M) (exteriorPower.lieMap (d + 1) f) =
      (n.choose d) • LinearMap.trace R M f := by
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
    trace_exteriorPower_lieMap_aux b f (Nat.le_add_left 1 d)

/-- **Trace of the infinitesimal exterior derivation action.** For an `R`-module `M` over a
commutative ring `R` equipped with a finite basis `b : Module.Basis I R M`, an endomorphism
`f : Module.End R M`, and any integer `1 ≤ d ≤ Fintype.card I`, the trace of
`exteriorPower.lieMap d f` on `⋀[R]^d M` equals
`((Fintype.card I - 1).choose (d - 1)) • LinearMap.trace R M f`. -/
theorem Module.Basis.trace_exteriorPower_lieMap {I : Type*} [Fintype I]
    (b : Module.Basis I R M) (f : Module.End R M) {d : ℕ} (hd : 1 ≤ d)
    (hdi : d ≤ Fintype.card I) :
    LinearMap.trace R (⋀[R]^d M) (exteriorPower.lieMap d f) =
      (Fintype.card I - 1).choose (d - 1) • LinearMap.trace R M f := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (hd.trans hdi)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hd
  let e : I ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp [hn])
  let b' : Module.Basis (Fin (n + 1)) R M := b.reindex e
  simpa only [hn, Nat.add_sub_cancel] using b'.trace_exteriorPower_lieMap_succ f k

/-- Above the cardinality of a finite basis `b : Module.Basis I R M` (`Fintype.card I < d`, which
includes every `d ≥ 1` when `I` is empty), the exterior power `⋀[R]^d M` has an empty basis and
`LinearMap.trace R (⋀[R]^d M) (exteriorPower.lieMap d f) = 0`. -/
theorem Module.Basis.trace_exteriorPower_lieMap_of_lt {I : Type*} [Fintype I]
    (b : Module.Basis I R M) (f : Module.End R M) {d : ℕ} (hd : Fintype.card I < d) :
    LinearMap.trace R (⋀[R]^d M) (exteriorPower.lieMap d f) = 0 := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hemp : IsEmpty (Set.powersetCard I d) := by
    rw [← not_nonempty_iff, Set.powersetCard.nonempty_iff, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hd.not_ge
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower d), Matrix.trace]
  simp

end TraceLieMap

/-! ### The Sylvester–Franke theorem for compound matrices and exterior powers -/

section SylvesterFranke

/-- The determinant of the order-`k` compound matrix `A.compound k` equals the determinant
of the induced `k`-th exterior power endomorphism `exteriorPower.map k A.toLin'`. -/
theorem Matrix.det_compound_eq_det_exteriorPower_map {R : Type*} [CommRing R] {ι : Type*}
    [LinearOrder ι] [Fintype ι] (A : Matrix ι ι R) (k : ℕ) :
    (A.compound k).det = LinearMap.det (exteriorPower.map k A.toLin') := by
  rw [← Matrix.toMatrix_exteriorPower_map_toLin', LinearMap.det_toMatrix]

/-- In degree zero, the determinant of `exteriorPower.map 0 f` is `1`. -/
@[simp]
theorem exteriorPower.det_map_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) :
    LinearMap.det (exteriorPower.map 0 f) = 1 := by
  have hid : exteriorPower.map 0 f = LinearMap.id :=
    (LinearMap.cancel_left (exteriorPower.zeroEquiv R M).injective).mp
      (by simpa only [LinearMap.comp_id] using exteriorPower.zeroEquiv_naturality f)
  rw [hid, LinearMap.det_id]

/-- When `n < k`, the order-`k` compound matrix of an `n × n` matrix is indexed by an empty type
and therefore has determinant `1`. -/
theorem Matrix.det_compound_of_lt {R : Type*} [CommRing R] {n k : ℕ} (hnk : n < k)
    (A : Matrix (Fin n) (Fin n) R) :
    (A.compound k).det = 1 :=
  Matrix.det_compound_of_gt (by simpa using hnk) A

/-- When `Fintype.card I < k`, the exterior power `⋀[R]^k M` of a module with basis `b` indexed
by `I` has an empty basis, so `LinearMap.det (exteriorPower.map k f) = 1`. -/
theorem Module.Basis.det_exteriorPower_map_of_lt {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype I] (b : Module.Basis I R M) (f : M →ₗ[R] M) {k : ℕ}
    (hk : Fintype.card I < k) :
    LinearMap.det (exteriorPower.map k f) = 1 :=
  b.det_exteriorPower_map_of_gt hk f

end SylvesterFranke

/-! ### Kernel of the degree-`k` exterior power action on automorphisms -/

section KernelMap

private def finConsEmbedding {ι : Type*} {m : ℕ} (x : ι) (u : Fin m ↪ ι)
    (hx : ∀ r : Fin m, u r ≠ x) : Fin (m + 1) ↪ ι where
  toFun := Fin.cons x u
  inj' a b hab := by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' => exact False.elim (hx b' hab.symm)
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact False.elim (hx a' hab)
      | succ b' => exact congrArg Fin.succ (u.injective hab)

private lemma exists_fin_embedding_disjoint {ι : Type*}
    (S : Finset ι) :
    ∀ (m : ℕ), ((S.card + m : ℕ) : ENat) ≤ ENat.card ι →
      ∃ u : Fin m ↪ ι, ∀ r : Fin m, u r ∉ S
  | 0, _ => ⟨⟨Fin.elim0, fun r ↦ Fin.elim0 r⟩, fun r ↦ Fin.elim0 r⟩
  | m + 1, hcard => by
    classical
    have hex : ∃ x : ι, x ∉ S := by
      by_contra! hall
      have hinj : Function.Injective (fun x : ι ↦ (⟨x, hall x⟩ : {y // y ∈ S})) :=
        fun _ _ h ↦ congrArg Subtype.val h
      have hle : ENat.card ι ≤ (S.card : ENat) := by
        calc
          ENat.card ι ≤ ENat.card {y // y ∈ S} := ENat.card_le_card_of_injective hinj
          _ = (Fintype.card {y // y ∈ S} : ENat) := ENat.card_eq_coe_fintype_card
          _ = (S.card : ENat) := by rw [Fintype.card_coe]
      have hlt : ((S.card : ℕ) : ENat) < ((S.card + (m + 1) : ℕ) : ENat) := by
        exact_mod_cast Nat.lt_add_of_pos_right (Nat.succ_pos m)
      exact not_lt_of_ge (hcard.trans hle) hlt
    obtain ⟨x, hx⟩ := hex
    have hcard' : (((insert x S).card + m : ℕ) : ENat) ≤ ENat.card ι := by
      rw [Finset.card_insert_of_notMem hx]
      convert hcard using 2
      omega
    obtain ⟨u', hu'⟩ := exists_fin_embedding_disjoint (insert x S) m hcard'
    refine ⟨finConsEmbedding x u' (fun r hrx ↦ hu' r (Finset.mem_insert.mpr (Or.inl hrx))), ?_⟩
    intro r
    cases r using Fin.cases with
    | zero => exact hx
    | succ r' => exact fun hmem ↦ hu' r' (Finset.mem_insert_of_mem hmem)

/-- **Kernel of the degree-`k` exterior power action on linear maps.** Let `M` be an `R`-module
over a commutative ring `R` admitting a basis `b : Module.Basis ι R M`, and let `k ≥ 1` with
`(k + 1 : ℕ) ≤ ENat.card ι`. Then `exteriorPower.map k f = LinearMap.id` if and only if
`f = c • LinearMap.id` for some scalar `c : R` satisfying `c ^ k = 1`. -/
theorem Module.Basis.exteriorPower_map_linearMap_eq_id_iff_of_lt {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) {k : ℕ} (hk : 1 ≤ k)
    (hι : (k + 1 : ℕ) ≤ ENat.card ι) (f : M →ₗ[R] M) :
    exteriorPower.map k f = LinearMap.id ↔
      ∃ c : R, c ^ k = 1 ∧ f = c • LinearMap.id := by
  classical
  constructor
  · intro hf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
    have hoff (i j : ι) (hij : i ≠ j) : b.coord j (f (b i)) = 0 := by
      have hcardS : ((({i, j} : Finset ι).card + m : ℕ) : ENat) ≤ ENat.card ι := by
        have hle2 : ({i, j} : Finset ι).card ≤ 2 :=
          (Finset.card_insert_le i {j}).trans (by simp)
        have hnat : ((({i, j} : Finset ι).card + m : ℕ) : ENat) ≤ ((m + 1 + 1 : ℕ) : ENat) :=
          Nat.cast_le.mpr (by omega)
        exact hnat.trans hι
      obtain ⟨u, hu⟩ := exists_fin_embedding_disjoint ({i, j} : Finset ι) m hcardS
      have hu_i : ∀ r : Fin m, u r ≠ i := fun r hr ↦ hu r (by simp [hr])
      have hu_j : ∀ r : Fin m, u r ≠ j := fun r hr ↦ hu r (by simp [hr])
      let idx : Fin (m + 1) ↪ ι := finConsEmbedding i u hu_i
      have hidx_ne_j : ∀ a : Fin (m + 1), idx a ≠ j := by
        intro a
        cases a using Fin.cases with
        | zero => exact hij
        | succ r => exact hu_j r
      let v : Fin (m + 1) → M := fun a ↦ b (idx a)
      have hv := LinearMap.congr_fun hf (exteriorPower.ιMulti R (m + 1) v)
      rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply] at hv
      have hw := congrArg
        (fun z ↦ exteriorPower.wedge R M (m + 1) 1 z (exteriorPower.ιMulti R 1 ![f (b i)])) hv
      rw [exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti,
        Fin.append_right_eq_snoc, Fin.append_right_eq_snoc] at hw
      dsimp only [Matrix.cons_val_zero] at hw
      have hlhs_zero : exteriorPower.ιMulti R (m + 2) (Fin.snoc (f ∘ v) (f (b i))) = 0 := by
        refine (exteriorPower.ιMulti R (m + 2)).map_eq_zero_of_eq
          (Fin.snoc (f ∘ v) (f (b i))) (i := (0 : Fin (m + 1)).castSucc) (j := Fin.last (m + 1))
          ?_ (Fin.castSucc_lt_last 0).ne
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      let w : Fin (m + 2) → M := Fin.snoc v (f (b i))
      change exteriorPower.ιMulti R (m + 2) (Fin.snoc (f ∘ v) (f (b i))) =
        exteriorPower.ιMulti R (m + 2) w at hw
      rw [hlhs_zero] at hw
      let φ : Fin (m + 2) → Module.Dual R M :=
        Fin.snoc (fun a ↦ b.coord (idx a)) (b.coord j)
      have hpair := congrArg
        (exteriorPower.pairingDual R M (m + 2) (exteriorPower.ιMulti R (m + 2) φ)) hw.symm
      rw [map_zero, exteriorPower.pairingDual_ιMulti_ιMulti] at hpair
      let B : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
        Matrix.of fun p q : Fin (m + 2) ↦ φ q (w p)
      have hlower : B.IsLowerTriangular := by
        intro p q hpq
        cases p using Fin.lastCases with
        | last => exact False.elim (not_lt_of_ge (Fin.le_last q) hpq)
        | cast p' =>
          cases q using Fin.lastCases with
          | last =>
            simp [B, φ, w, v, Fin.snoc_castSucc, Fin.snoc_last, Module.Basis.coord_apply,
              Finsupp.single_eq_of_ne (hidx_ne_j p').symm]
          | cast q' =>
            have hpq' : p' ≠ q' := (Fin.castSucc_lt_castSucc_iff.mp hpq).ne
            simp [B, φ, w, v, Fin.snoc_castSucc, Module.Basis.coord_apply,
              Finsupp.single_eq_of_ne (idx.injective.ne hpq').symm]
      have hdetB : B.det = b.coord j (f (b i)) := by
        rw [Matrix.det_of_isLowerTriangular B hlower, Fin.prod_univ_castSucc]
        have hones : (∏ a : Fin (m + 1), B a.castSucc a.castSucc) = 1 := by
          refine Finset.prod_eq_one fun a _ ↦ ?_
          simp [B, φ, w, v, Fin.snoc_castSucc]
        rw [hones, one_mul]
        simp [B, φ, w, Fin.snoc_last]
      exact hdetB.symm.trans hpair
    let c : ι → R := fun i ↦ b.coord i (f (b i))
    have hf_apply (i : ι) : f (b i) = c i • b i := by
      apply b.repr.injective
      ext j
      by_cases hij : i = j
      · subst hij
        simp [c, Module.Basis.coord_apply]
      · simp [← Module.Basis.coord_apply, hoff i j hij, Ne.symm hij]
    have hprod (idx : Fin (m + 1) ↪ ι) : (∏ a : Fin (m + 1), c (idx a)) = 1 := by
      have hv := LinearMap.congr_fun hf (exteriorPower.ιMulti R (m + 1) (fun a ↦ b (idx a)))
      rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply] at hv
      have hfun : (f ∘ fun a ↦ b (idx a)) = fun a ↦ c (idx a) • b (idx a) := by
        funext a
        exact hf_apply (idx a)
      rw [hfun, (exteriorPower.ιMulti R (m + 1)).map_smul_univ] at hv
      have hp := congrArg
        (exteriorPower.pairingDual R M (m + 1)
          (exteriorPower.ιMulti R (m + 1) (fun a ↦ b.coord (idx a)))) hv
      rw [map_smul, exteriorPower.pairingDual_ιMulti_ιMulti, smul_eq_mul] at hp
      have hmat_one :
          (Matrix.of fun p q : Fin (m + 1) ↦ b.coord (idx q) (b (idx p))) = 1 := by
        ext p q
        by_cases hpq : p = q
        · subst hpq
          simp
        · simp [Module.Basis.coord_apply, Finsupp.single_eq_of_ne (idx.injective.ne hpq).symm, hpq]
      rw [hmat_one, Matrix.det_one, mul_one] at hp
      exact hp
    have hpos : 0 < ENat.card ι := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos (m + 1)) hι
    obtain ⟨i₀⟩ := (ENat.card_pos_iff_nonempty ι).mp hpos
    have hsame (i : ι) : c i = c i₀ := by
      by_cases hii₀ : i = i₀
      · rw [hii₀]
      · have hcardS : ((({i, i₀} : Finset ι).card + m : ℕ) : ENat) ≤ ENat.card ι := by
          have hle2 : ({i, i₀} : Finset ι).card ≤ 2 :=
            (Finset.card_insert_le i {i₀}).trans (by simp)
          have hnat : ((({i, i₀} : Finset ι).card + m : ℕ) : ENat) ≤ ((m + 1 + 1 : ℕ) : ENat) :=
            Nat.cast_le.mpr (by omega)
          exact hnat.trans hι
        obtain ⟨u, hu⟩ := exists_fin_embedding_disjoint ({i, i₀} : Finset ι) m hcardS
        have hu_i : ∀ r : Fin m, u r ≠ i := fun r hr ↦ hu r (by simp [hr])
        have hu_i₀ : ∀ r : Fin m, u r ≠ i₀ := fun r hr ↦ hu r (by simp [hr])
        have hi_prod := hprod (finConsEmbedding i u hu_i)
        have hi₀_prod := hprod (finConsEmbedding i₀ u hu_i₀)
        rw [Fin.prod_univ_succ] at hi_prod hi₀_prod
        change c i * ∏ r : Fin m, c (u r) = 1 at hi_prod
        change c i₀ * ∏ r : Fin m, c (u r) = 1 at hi₀_prod
        calc
          c i = c i * 1 := (mul_one (c i)).symm
          _ = c i * (c i₀ * ∏ r : Fin m, c (u r)) := by rw [hi₀_prod]
          _ = (c i * ∏ r : Fin m, c (u r)) * c i₀ := by ring
          _ = 1 * c i₀ := by rw [hi_prod]
          _ = c i₀ := one_mul (c i₀)
    have hscalar : f = c i₀ • LinearMap.id := by
      refine b.ext fun i ↦ ?_
      rw [hf_apply i, hsame i, LinearMap.smul_apply, LinearMap.id_apply]
    have hpow : c i₀ ^ (m + 1) = 1 := by
      have hcardS : ((({i₀} : Finset ι).card + m : ℕ) : ENat) ≤ ENat.card ι := by
        rw [Finset.card_singleton]
        have hnat : (((1 + m : ℕ)) : ENat) ≤ ((m + 1 + 1 : ℕ) : ENat) :=
          Nat.cast_le.mpr (by omega)
        exact hnat.trans hι
      obtain ⟨u, hu⟩ := exists_fin_embedding_disjoint ({i₀} : Finset ι) m hcardS
      have hu_i₀ : ∀ r : Fin m, u r ≠ i₀ := fun r hr ↦ hu r (by simp [hr])
      have hp := hprod (finConsEmbedding i₀ u hu_i₀)
      have hconst : (∏ a : Fin (m + 1), c (finConsEmbedding i₀ u hu_i₀ a)) = c i₀ ^ (m + 1) := by
        calc
          (∏ a : Fin (m + 1), c (finConsEmbedding i₀ u hu_i₀ a))
              = ∏ _ : Fin (m + 1), c i₀ := Finset.prod_congr rfl fun a _ ↦ hsame _
          _ = c i₀ ^ (m + 1) := by simp
      exact hconst.symm.trans hp
    exact ⟨c i₀, hpow, hscalar⟩
  · rintro ⟨c, hc, rfl⟩
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply, Function.comp_def]
    rw [(exteriorPower.ιMulti R k).map_smul_univ (fun _ ↦ c) v]
    simp [hc]

/-- **Kernel of the degree-`k` exterior power action on module automorphisms.** Let `M` be an
`R`-module over a commutative ring `R` admitting a basis `b : Module.Basis ι R M`, and let `k ≥ 1`
with `(k + 1 : ℕ) ≤ ENat.card ι`. An automorphism `f : M ≃ₗ[R] M` acts as the identity on
`⋀[R]^k M` if and only if `f` is scalar multiplication by `c : R` satisfying `c ^ k = 1`. -/
theorem Module.Basis.exteriorPower_map_eq_id_iff_of_lt {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) {k : ℕ} (hk : 1 ≤ k)
    (hι : (k + 1 : ℕ) ≤ ENat.card ι) (f : M ≃ₗ[R] M) :
    exteriorPower.map k f.toLinearMap = LinearMap.id ↔
      ∃ c : R, c ^ k = 1 ∧ f.toLinearMap = c • LinearMap.id :=
  b.exteriorPower_map_linearMap_eq_id_iff_of_lt hk hι f.toLinearMap

/-- **Top-degree rank-bound sharpness.** On a module admitting a `Fin k`-indexed basis, every
endomorphism of determinant `1` acts as the identity on `⋀[R]^k M`. -/
theorem Module.Basis.exteriorPower_map_top_eq_id_of_det_eq_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {k : ℕ} (b : Module.Basis (Fin k) R M) {f : M →ₗ[R] M}
    (hf : LinearMap.det f = 1) :
    exteriorPower.map k f = LinearMap.id := by
  rw [b.map_exteriorPower_top_eq_det_smul f, hf, one_smul]

/-- **Sharpness witness at `k = 2` in rank `2`.** On `Fin 2 → ℤ`, the unipotent shear automorphism
given by `Matrix.of ![![1, 1], ![0, 1]]` satisfies `exteriorPower.map 2 shear = LinearMap.id` yet
is not a scalar multiple of `LinearMap.id`, showing that `(k + 1 : ℕ) ≤ ENat.card ι` in
`Module.Basis.exteriorPower_map_eq_id_iff_of_lt` cannot be relaxed to `k ≤ ENat.card ι`. -/
theorem exteriorPower.exists_map_two_eq_id_not_smul_id_fin_two :
    ∃ shear : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ),
      exteriorPower.map 2 shear.toLinearMap = LinearMap.id ∧
        ¬ ∃ c : ℤ, shear.toLinearMap = c • LinearMap.id := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  let shear : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hBA, Matrix.mulVecLin_one])
  refine ⟨shear, ?_, ?_⟩
  · apply (Pi.basisFun ℤ (Fin 2)).exteriorPower_map_top_eq_id_of_det_eq_one
    change LinearMap.det A.mulVecLin = 1
    rw [Matrix.det_mulVecLin, Matrix.det_fin_two_of]
    norm_num
  · rintro ⟨c, hc⟩
    have h01 := congrArg (fun g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![0, 1] 0) hc
    simp [shear, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h01

/-- **Nontrivial non-`±1` witness at `k = 3`.** Over `ZMod 7` on `Fin 4 → ZMod 7`, scalar
multiplication by `2` is a linear automorphism acting as the identity on
`⋀[ZMod 7]^3 (Fin 4 → ZMod 7)` while equal to neither `LinearMap.id` nor `-LinearMap.id`. -/
theorem exteriorPower.exists_map_three_eq_id_ne_id_ne_neg_id_zmod_seven :
    ∃ f : (Fin 4 → ZMod 7) ≃ₗ[ZMod 7] (Fin 4 → ZMod 7),
      exteriorPower.map 3 f.toLinearMap = LinearMap.id ∧
        f.toLinearMap ≠ LinearMap.id ∧ f.toLinearMap ≠ -LinearMap.id := by
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h42 : (4 : ZMod 7) * 2 = 1 := by decide
  let f : (Fin 4 → ZMod 7) ≃ₗ[ZMod 7] (Fin 4 → ZMod 7) :=
    LinearEquiv.ofLinearMap ((2 : ZMod 7) • LinearMap.id) ((4 : ZMod 7) • LinearMap.id)
      (by ext i; simp [← mul_assoc, h24])
      (by ext i; simp [← mul_assoc, h42])
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [(Pi.basisFun (ZMod 7) (Fin 4)).exteriorPower_map_eq_id_iff_of_lt (by omega)
      (by simp [ENat.card_eq_coe_fintype_card])]
    exact ⟨2, by decide, rfl⟩
  · intro h
    have h0 : (2 : ZMod 7) = 1 := by
      simpa [f] using congrArg (fun g : (Fin 4 → ZMod 7) →ₗ[ZMod 7] (Fin 4 → ZMod 7) ↦
        g (Pi.single 0 1) 0) h
    exact absurd h0 (by decide)
  · intro h
    have h0 : (2 : ZMod 7) = -1 := by
      simpa [f] using congrArg (fun g : (Fin 4 → ZMod 7) →ₗ[ZMod 7] (Fin 4 → ZMod 7) ↦
        g (Pi.single 0 1) 0) h
    exact absurd h0 (by decide)

end KernelMap
