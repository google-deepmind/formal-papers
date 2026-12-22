module

public import PaperLib.RingTheory.Henselian.LocalAlgebra.Decomposition

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Finite-Algebra Characterizations of Henselian Local Rings

This module proves the 5-way finite-algebra characterization of Henselian local rings
(`TauCeti.HenselianLocalRing.henselianLocalRing_tfae`) via `Polynomial.IsMonicIndecomposable` and
`algEquivPiQuotientConnectedComponentsIdeal`, together with its 7-way refinement over local integral
domains (`TauCeti.HenselianLocalRing.henselianLocalRing_tfae_of_isDomain`).

## Main declarations

* `TauCeti.HenselianLocalRing.henselianLocalRing_tfae`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_of_forall_isLocalRing_adjoinRoot_irreducible`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_of_forall_finite_isDomain_isLocalRing`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_tfae_of_isDomain`.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti.HenselianLocalRing

universe u

section FiniteAlgebraTFAE

private theorem henselianLocalRing_of_forall_isMonicIndecomposable {R : Type u} [CommRing R]
    [IsLocalRing R]
    (he : ∀ g : R[X], g.IsMonicIndecomposable → IsLocalRing (AdjoinRoot g)) :
    HenselianLocalRing R where
  is_henselian f hf a₀ hfa₀ hder := by
    obtain ⟨l, hl_ind, hl_prod⟩ := hf.exists_list_prod_isMonicIndecomposable
    let κ := ResidueField R
    have hfbar_root : (f.map (residue R)).eval (residue R a₀) = 0 := by
      rw [eval_map_apply, (residue_eq_zero_iff _).mpr hfa₀]
    have hfbar_der : (f.map (residue R)).derivative.eval (residue R a₀) ≠ 0 := by
      rw [derivative_map, eval_map_apply, residue_ne_zero_iff_isUnit]; exact hder
    have hl_eval : ((l.map fun p ↦ (p.map (residue R)).eval (residue R a₀)).prod : κ) = 0 := by
      have h1 : (l.map fun p ↦ (p.map (residue R)).eval (residue R a₀)) =
          (l.map (Polynomial.map (residue R))).map (Polynomial.eval (residue R a₀)) := by
        rw [List.map_map]; rfl
      rw [h1, ← Polynomial.eval_list_prod, ← Polynomial.map_list_prod, hl_prod, hfbar_root]
    obtain ⟨g, hg_mem, hgbar_root⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hl_eval)
    have hg_ind : g.IsMonicIndecomposable := hl_ind g hg_mem
    have hg_mon : g.Monic := (Polynomial.isMonicIndecomposable_iff.mp hg_ind).1
    obtain ⟨H, hf_gH⟩ : g ∣ f := hl_prod ▸ List.dvd_prod hg_mem
    have hgbar_der : (g.map (residue R)).derivative.eval (residue R a₀) ≠ 0 := fun hg_der0 ↦
      hfbar_der <| by
        rw [hf_gH, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul,
          hg_der0, zero_mul, zero_add, hgbar_root, zero_mul]
    let qbar : κ[X] := (g.map (residue R)) /ₘ (X - C (residue R a₀))
    have hgbar_fac : (X - C (residue R a₀)) * qbar = g.map (residue R) :=
      mul_divByMonic_eq_iff_isRoot.mpr hgbar_root
    have hqbar_eval : qbar.eval (residue R a₀) ≠ 0 := by
      have hder_eq := congrArg (fun p : κ[X] ↦ p.derivative.eval (residue R a₀)) hgbar_fac
      simpa [derivative_mul] using hder_eq.trans_ne hgbar_der
    have hS_loc : IsLocalRing (AdjoinRoot g) := he g hg_ind
    have hg_deg1 : g.natDegree = 1 := by
      have hg_pos : 1 ≤ g.natDegree := (Polynomial.isMonicIndecomposable_iff.mp hg_ind).2.1
      by_contra hne1
      have hqbar_mon : qbar.Monic :=
        (monic_X_sub_C (residue R a₀)).of_mul_monic_left (hgbar_fac ▸ hg_mon.map (residue R))
      have hqbar_deg : 1 ≤ qbar.natDegree := by
        have hsum := (monic_X_sub_C (residue R a₀)).natDegree_mul hqbar_mon
        rw [hgbar_fac, hg_mon.natDegree_map (residue R), natDegree_X_sub_C] at hsum; omega
      let T := AdjoinRoot (g.map (residue R))
      have : Nontrivial T := (AdjoinRoot.nontrivial_iff_of_monic (hg_mon.map _)).mpr (by
        rw [degree_eq_natDegree (hg_mon.map _).ne_zero, hg_mon.natDegree_map]
        exact_mod_cast (by omega : 0 < g.natDegree))
      have hT_loc : IsLocalRing T := .of_surjective'
        (AdjoinRoot.map (residue R) g (g.map (residue R)) dvd_rfl)
        (AdjoinRoot.map_surjective residue_surjective dvd_rfl)
      let ev₁ : T →+* κ := AdjoinRoot.lift (RingHom.id κ) (residue R a₀) (by rwa [eval₂_id])
      have hm₁_max : (RingHom.ker ev₁).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective ev₁ fun z ↦ ⟨AdjoinRoot.of _ z, AdjoinRoot.lift_of _⟩
      have : Nontrivial (AdjoinRoot qbar) := (AdjoinRoot.nontrivial_iff_of_monic hqbar_mon).mpr (by
        rw [degree_eq_natDegree hqbar_mon.ne_zero]; exact_mod_cast (by omega : 0 < qbar.natDegree))
      obtain ⟨mq, hmq⟩ := Ideal.exists_maximal (AdjoinRoot qbar)
      let proj_q : T →+* AdjoinRoot qbar :=
        AdjoinRoot.map (RingHom.id κ) (g.map (residue R)) qbar ⟨X - C (residue R a₀), by
          rw [Polynomial.map_id, ← hgbar_fac, mul_comm]⟩
      have hm₂_max : (mq.comap proj_q).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective proj_q
          (AdjoinRoot.map_surjective Function.surjective_id _)
      have hm_eq : RingHom.ker ev₁ = mq.comap proj_q :=
        (IsLocalRing.eq_maximalIdeal hm₁_max).trans (IsLocalRing.eq_maximalIdeal hm₂_max).symm
      have hq_in_m₂ : AdjoinRoot.mk (g.map (residue R)) qbar ∈ mq.comap proj_q := by
        change (AdjoinRoot.map (RingHom.id κ) (g.map (residue R)) qbar _)
          (AdjoinRoot.mk _ qbar) ∈ mq
        rw [AdjoinRoot.map_mk, Polynomial.map_id, AdjoinRoot.mk_self]
        exact mq.zero_mem
      rw [← hm_eq, RingHom.mem_ker] at hq_in_m₂
      have hev_q : ev₁ (AdjoinRoot.mk (g.map (residue R)) qbar) = qbar.eval (residue R a₀) := by
        change (AdjoinRoot.lift (RingHom.id κ) (residue R a₀) _) (AdjoinRoot.mk _ qbar) = _
        rw [AdjoinRoot.lift_mk, eval₂_id]
      exact hqbar_eval (hev_q ▸ hq_in_m₂)
    have hg_eq : g = X + C (g.coeff 0) := by
      have h1 := eq_X_add_C_of_natDegree_le_one hg_deg1.le
      rwa [← hg_deg1, hg_mon.coeff_natDegree, C_1, one_mul] at h1
    refine ⟨-g.coeff 0, by rw [IsRoot.def, hf_gH, hg_eq]; simp, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_neg]
    rw [hg_eq, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
      eval_C] at hgbar_root
    linear_combination -hgbar_root

/-- **Five-way finite-algebra product characterization of Henselian local rings.** Over a local ring
`R` in universe `u`, Henselianity is equivalent to connected-component product decomposition of
every module-finite commutative `R`-algebra, to finite local-product ring decomposition of every
module-finite commutative `R`-algebra, to locality of `AdjoinRoot f` for monic `f` with nontrivial
connected `AdjoinRoot f`, and to locality of `AdjoinRoot f` for monically indecomposable `f`. -/
theorem henselianLocalRing_tfae (R : Type u) [CommRing R] [IsLocalRing R] :
    List.TFAE
      [HenselianLocalRing R,
       ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
         ∃ (hfin : Finite (ConnectedComponents (PrimeSpectrum S))),
           let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum S)) :=
             have := hfin; inferInstance
           (∀ C : ConnectedComponents (PrimeSpectrum S),
             HenselianLocalRing (S ⧸ PrimeSpectrum.connectedComponentsIdeal C)) ∧
           Function.Bijective
             (AlgHom.pi fun C : ConnectedComponents (PrimeSpectrum S) ↦
               Ideal.Quotient.mkₐ R (PrimeSpectrum.connectedComponentsIdeal C)),
       ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
         ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, CommRing (A i)),
           (∀ i, IsLocalRing (A i)) ∧ Nonempty (S ≃+* ∀ i, A i),
       ∀ f : R[X], f.Monic → Nontrivial (AdjoinRoot f) →
         (∀ e : AdjoinRoot f, IsIdempotentElem e → e = 0 ∨ e = 1) →
         IsLocalRing (AdjoinRoot f),
       ∀ f : R[X], f.IsMonicIndecomposable → IsLocalRing (AdjoinRoot f)] := by
  tfae_have 1 → 2 := fun hR S _ _ _ ↦ by
    let _ := hR
    have hfin := finite_connectedComponents_primeSpectrum_of_finite R S
    let _ := discreteTopology_connectedComponents_primeSpectrum_of_finite R S
    refine ⟨hfin, fun C ↦ henselianLocalRing_quotient_connectedComponentsIdeal_of_finite R S C, ?_⟩
    convert (algEquivPiQuotientConnectedComponentsIdeal (R := R) (S := S)).bijective using 1
    ext s C
    exact (algEquivPiQuotientConnectedComponentsIdeal_apply (R := R) s C).symm
  tfae_have 2 → 3 := fun h2 S _ _ _ ↦ by
    classical
    obtain ⟨hfin, hloc, hbij⟩ := h2 S
    let _ : Fintype (ConnectedComponents (PrimeSpectrum S)) := Fintype.ofFinite _
    let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum S)) := inferInstance
    let e_idx := (Fintype.equivFin (ConnectedComponents (PrimeSpectrum S))).symm
    refine ⟨_, fun i ↦ S ⧸ PrimeSpectrum.connectedComponentsIdeal (e_idx i), inferInstance,
      fun i ↦ (hloc (e_idx i)).toIsLocalRing, ?_⟩
    let e_S := RingEquiv.ofBijective
      (AlgHom.pi fun C : ConnectedComponents (PrimeSpectrum S) ↦
        Ideal.Quotient.mkₐ R (PrimeSpectrum.connectedComponentsIdeal C)).toRingHom hbij
    exact ⟨e_S.trans (RingEquiv.piCongrLeft
      (fun C ↦ S ⧸ PrimeSpectrum.connectedComponentsIdeal C) e_idx).symm⟩
  tfae_have 3 → 4 := fun h3 f hf _ hidem ↦ by
    classical
    have : Module.Finite R (AdjoinRoot f) := hf.finite_adjoinRoot
    obtain ⟨n, A, _, hAloc, ⟨φ⟩⟩ := h3 (AdjoinRoot f)
    rcases n with _ | _ | m
    · exact False.elim (not_subsingleton (AdjoinRoot f) φ.injective.subsingleton)
    · let i0 : Fin (0 + 1) := 0
      let e1 : (∀ i : Fin (0 + 1), A i) ≃+* A i0 :=
        { toFun := fun g ↦ g i0
          invFun := fun a i ↦ Fin.eq_zero i ▸ a
          left_inv := fun g ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      have : IsLocalRing (A i0) := hAloc i0
      exact .of_surjective' (φ.trans e1).symm.toRingHom (φ.trans e1).symm.surjective
    · exfalso
      let i0 : Fin (m + 2) := ⟨0, by omega⟩
      let i1 : Fin (m + 2) := ⟨1, by omega⟩
      have hi10 : i1 ≠ i0 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
      let u : ∀ i : Fin (m + 2), A i := fun i ↦ if i = i0 then 1 else 0
      have hu_idem : IsIdempotentElem u := by
        ext i
        change (if i = i0 then (1 : A i) else 0) * (if i = i0 then 1 else 0) =
          (if i = i0 then (1 : A i) else 0)
        split_ifs <;> simp
      rcases hidem (φ.symm u) (hu_idem.map φ.symm.toRingHom) with h0 | h1
      · have := hAloc i0
        exact one_ne_zero (α := A i0) (by simpa [u] using congrFun (congrArg φ h0) i0)
      · have := hAloc i1
        exact zero_ne_one (α := A i1) (by simpa [u, hi10] using congrFun (congrArg φ h1) i1)
  tfae_have 4 → 5 := fun h4 f hfind ↦ by
    have hfind' := Polynomial.isMonicIndecomposable_iff.mp hfind
    have hf : f.Monic := hfind'.1
    have hdeg : 1 ≤ f.natDegree := hfind'.2.1
    have hnt : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr (by
      rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast (by omega : 0 < f.natDegree))
    refine h4 f hf hnt fun e he ↦ ?_
    by_contra! hne
    exact hfind'.2.2 (hf.exists_monic_mul_eq_of_isIdempotentElem he hne.1 hne.2)
  tfae_have 5 → 1 := henselianLocalRing_of_forall_isMonicIndecomposable
  tfae_finish

/-- Over an integral domain `R`, if `AdjoinRoot f` is a local ring for every monic irreducible
polynomial `f : R[X]`, then `R` is a Henselian local ring (indeed `X : R[X]` already witnesses
`IsLocalRing R`). -/
theorem henselianLocalRing_of_forall_isLocalRing_adjoinRoot_irreducible {R : Type u} [CommRing R]
    [IsDomain R] (hf : ∀ f : R[X], f.Monic → Irreducible f → IsLocalRing (AdjoinRoot f)) :
    HenselianLocalRing R := by
  have : IsLocalRing (AdjoinRoot (X : R[X])) :=
    hf X monic_X (monic_X.irreducible_of_degree_eq_one degree_X)
  have : IsLocalRing R := .of_surjective'
    (AdjoinRoot.lift (RingHom.id R) 0 (by simp))
    fun r ↦ ⟨AdjoinRoot.of X r, AdjoinRoot.lift_of _⟩
  exact henselianLocalRing_of_forall_isMonicIndecomposable fun g hg ↦
    let hmon := (Polynomial.isMonicIndecomposable_iff.mp hg).1
    hf g hmon ((hmon.isMonicIndecomposable_iff_irreducible).mp hg)

/-- Nakayama descent step for `henselianLocalRing_of_forall_finite_isDomain_isLocalRing`: if
`αK : K` is integral over a local domain `R` with fraction field `K`, `R[αK]` is local with
`αK ∈ 𝔪_{R[αK]}`, and `αK` is a root of a polynomial `f : R[X]` with `f(0) ∈ 𝔪_R` and `f'(0) ∈ Rˣ`,
then `αK = algebraMap R K a` for some `a ∈ 𝔪_R` with `f.IsRoot a`. -/
private theorem exists_isRoot_mem_maximalIdeal_of_adjoin_local {R K : Type u} [CommRing R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] {f : R[X]}
    (hf0 : f.eval 0 ∈ maximalIdeal R) (hder : IsUnit (f.derivative.eval 0))
    {αK : K} (hαK_int : IsIntegral R αK) (hf_αK : aeval αK f = 0)
    (hAloc : IsLocalRing (Algebra.adjoin R ({αK} : Set K)))
    (hα_max : (⟨αK, Algebra.subset_adjoin (Set.mem_singleton αK)⟩ :
      Algebra.adjoin R ({αK} : Set K)) ∈
        @maximalIdeal (Algebra.adjoin R ({αK} : Set K)) _ hAloc) :
    ∃ a : R, f.IsRoot a ∧ a ∈ maximalIdeal R := by
  let A : Subalgebra R K := Algebra.adjoin R {αK}
  let _ : IsLocalRing A := hAloc
  have : Module.Finite R A := .of_fg hαK_int.fg_adjoin_singleton
  let αA : A := ⟨αK, Algebra.subset_adjoin (Set.mem_singleton αK)⟩
  have hαA_max : αA ∈ maximalIdeal A := hα_max
  have hf_αA : (f.map (algebraMap R A)).eval αA = 0 := Subtype.val_injective <| by
    change (A.val : A →+* K) ((f.map (algebraMap R A)).eval αA) = 0
    rw [← eval_map_apply (A.val : A →+* K), Polynomial.map_map]
    simpa [aeval_def] using hf_αK
  obtain ⟨cA, hcA⟩ := (f.map (algebraMap R A)).exists_mul_sq_add_linear_part_eq_eval_add 0 αA
  rw [zero_add, hf_αA] at hcA
  have hlin : (cA * αA + (f.map (algebraMap R A)).derivative.eval 0) * αA =
      -(f.map (algebraMap R A)).eval 0 := by linear_combination hcA
  have huA : IsUnit (cA * αA + (f.map (algebraMap R A)).derivative.eval 0) := by
    rw [derivative_map, ← map_zero (algebraMap R A), eval_map_apply]
    refine notMem_maximalIdeal.mp fun hmem ↦ notMem_maximalIdeal.mpr (hder.map (algebraMap R A)) ?_
    simpa using sub_mem hmem ((maximalIdeal A).mul_mem_left cA hαA_max)
  have hαA_mem_map : αA ∈ (maximalIdeal R).map (algebraMap R A) := by
    rw [← ((maximalIdeal R).map (algebraMap R A)).unit_mul_mem_iff_mem huA, hlin,
      ← map_zero (algebraMap R A), eval_map_apply]
    exact neg_mem (Ideal.mem_map_of_mem (algebraMap R A) hf0)
  have hpow_mem : ∀ k : ℕ, αA ^ k ∈ (⊥ : Subalgebra R A).toSubmodule ⊔
      (maximalIdeal R) • (⊤ : Submodule R A) := fun k ↦ by
    rcases k with _ | k
    · exact Submodule.mem_sup_left (by rw [pow_zero]; exact one_mem (⊥ : Subalgebra R A))
    · refine Submodule.mem_sup_right ?_
      rw [Ideal.smul_top_eq_map, pow_succ']
      exact (Submodule.restrictScalars_mem R _ _).mpr (Ideal.mul_mem_right (αA ^ k) _ hαA_mem_map)
  have hA_bot : (⊤ : Submodule R A) ≤ (⊥ : Subalgebra R A).toSubmodule :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).ge fun x _ ↦ by
        have hy : x.val ∈ Algebra.adjoin R {αK} := x.property
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
        obtain ⟨p, hp⟩ := hy
        have hpx : aeval αA p = x := Subtype.ext (by simpa [aeval_def, eval₂_eq_sum_range] using hp)
        rw [← hpx, aeval_eq_sum_range]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hpow_mem i)
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hA_bot (Submodule.mem_top : αA ∈ (⊤ : Submodule R A)))
  refine ⟨a, ?_, ?_⟩
  · apply IsFractionRing.injective R K
    rw [map_zero]
    change (A.val : A →+* K) (algebraMap R A (f.eval a)) = 0
    rw [← eval_map_apply, ha, hf_αA, map_zero]
  · rw [← Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal A), Ideal.mem_comap, ha]
    exact hαA_max

/-- Over an integral domain `R` in universe `u`, if every module-finite `R`-algebra `S : Type u`
that is an integral domain is a local ring, then `R` is a Henselian local ring. -/
theorem henselianLocalRing_of_forall_finite_isDomain_isLocalRing {R : Type u} [CommRing R]
    [IsDomain R]
    (hg : ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] [IsDomain S],
      IsLocalRing S) :
    HenselianLocalRing R := by
  classical
  have : IsLocalRing R := hg R
  refine { is_henselian := ?_ }
  suffices h0 : ∀ (f : R[X]), f.Monic → f.eval 0 ∈ maximalIdeal R →
      IsUnit (f.derivative.eval 0) → ∃ a : R, f.IsRoot a ∧ a ∈ maximalIdeal R by
    intro f hf a₀ hfa₀ hder
    let g : R[X] := f.comp (X + C a₀)
    obtain ⟨b, hb, hbm⟩ := h0 g (hf.comp (monic_X_add_C a₀) (by simp))
      (by simpa [g] using hfa₀) (by simpa [g, derivative_comp] using hder)
    exact ⟨b + a₀, by simpa [IsRoot, g] using hb, by simpa using hbm⟩
  intro f hf hf0 hder
  let K : Type u := FractionRing R
  let fK : K[X] := f.map (algebraMap R K)
  let L : Type u := fK.SplittingField
  have : Normal K L := Polynomial.SplittingField.instNormal fK
  have : Algebra.IsAlgebraic K L := inferInstance
  have hsplits : (f.map (algebraMap R L)).Splits := by
    rw [IsScalarTower.algebraMap_eq R K L, ← Polynomial.map_map]
    exact Polynomial.SplittingField.splits fK
  let rts : Multiset L := (f.map (algebraMap R L)).roots
  let B : Subalgebra R L := Algebra.adjoin R (rts.toFinset : Set L)
  have : Module.Finite R B := .of_fg (fg_adjoin_of_finite (Finset.finite_toSet _) fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hf.map (algebraMap R L)).ne_zero] at hx
    exact ⟨f, hf, by rwa [← eval_map]⟩)
  have : IsLocalRing B := hg B
  have hcomap_B : (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R :=
    Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal B)
  let rtsB : Multiset B := rts.pmap
    (fun x hx ↦ (⟨x, Algebra.subset_adjoin (Multiset.mem_toFinset.mpr hx)⟩ : B)) fun _ h ↦ h
  have hmap_rtsB : rtsB.map B.val = rts := by simp [rtsB, Multiset.map_pmap, Multiset.pmap_eq_map]
  have hfB_eq : f.map (algebraMap R B) = (rtsB.map fun a ↦ X - C a).prod := by
    apply Polynomial.map_injective (B.val : B →+* L) Subtype.val_injective
    have h1 : (f.map (algebraMap R B)).map (B.val : B →+* L) = f.map (algebraMap R L) := by
      rw [Polynomial.map_map]; rfl
    rw [h1, hsplits.eq_prod_roots_of_monic (hf.map (algebraMap R L)), Polynomial.map_multiset_prod,
      Multiset.map_map]
    change (rts.map fun x ↦ X - C x).prod = _
    rw [← hmap_rtsB, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)
  let κB := ResidueField B
  let fbar : κB[X] := (f.map (algebraMap R B)).map (residue B)
  have hf_κB : fbar = ((rtsB.map (residue B)).map fun a ↦ X - C a).prod := by
    simp only [fbar, hfB_eq, Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)
  have heval0_κB : fbar.eval 0 = 0 := by
    have hmem : algebraMap R B (f.eval 0) ∈ maximalIdeal B := by
      rw [← Ideal.mem_comap, hcomap_B]; exact hf0
    have h1 : fbar.eval 0 = residue B (algebraMap R B (f.eval 0)) := by
      rw [show fbar = f.map ((residue B).comp (algebraMap R B)) by simp [fbar, Polynomial.map_map],
        ← map_zero ((residue B).comp (algebraMap R B)), eval_map_apply, RingHom.comp_apply]
    exact h1.trans ((residue_eq_zero_iff _).mpr hmem)
  have hder0_κB : fbar.derivative.eval 0 ≠ 0 := by
    have h1 : fbar.derivative.eval 0 = residue B (algebraMap R B (f.derivative.eval 0)) := by
      have hderiv_eq : fbar.derivative = f.derivative.map ((residue B).comp (algebraMap R B)) := by
        simp [fbar, Polynomial.map_map, derivative_map]
      rw [hderiv_eq, ← map_zero ((residue B).comp (algebraMap R B)), eval_map_apply,
        RingHom.comp_apply]
    rw [h1, residue_ne_zero_iff_isUnit]
    exact hder.map (algebraMap R B)
  have hfbar_roots : fbar.roots = rtsB.map (residue B) := by
    rw [hf_κB, roots_multiset_prod_X_sub_C]
  have h0_mem : (0 : κB) ∈ rtsB.map (residue B) := by
    rw [← hfbar_roots, mem_roots ((hf.map _).map _).ne_zero]; exact heval0_κB
  obtain ⟨αB, hαB_mem, hαB_res⟩ := Multiset.mem_map.mp h0_mem
  have hcount_le : Multiset.count (0 : κB) (rtsB.map (residue B)) ≤ 1 := by
    rw [← hfbar_roots, count_roots]
    by_contra! hgt
    obtain ⟨q, hq⟩ := (pow_dvd_pow (X - C (0 : κB)) (hgt : 2 ≤ _)).trans
      (pow_rootMultiplicity_dvd fbar 0)
    have hd : fbar.derivative.eval 0 = 0 := by
      have hd := congrArg (fun p : κB[X] ↦ p.derivative.eval 0) hq
      simpa [sq, derivative_mul] using hd
    exact hder0_κB hd
  have hαB_unique : ∀ βB ∈ rtsB, residue B βB = 0 → βB = αB := fun βB hβB hβ0 ↦ by
    by_contra hne
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hαB_mem
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.mp (ht ▸ hβB)).resolve_left hne)
    have hcnt : 2 ≤ Multiset.count (0 : κB) (rtsB.map (residue B)) := by
      rw [ht, ht']; simp [hαB_res, hβ0]
    omega
  let α : L := αB.val
  have hα_in_rts : α ∈ rts := hmap_rtsB ▸ Multiset.mem_map_of_mem B.val hαB_mem
  have hder_α : (f.map (algebraMap R L)).derivative.eval α ≠ 0 := fun h0 ↦ by
    have hB_der : (f.map (algebraMap R B)).derivative.eval αB = 0 := Subtype.val_injective <| by
      change (B.val : B →+* L) ((f.map (algebraMap R B)).derivative.eval αB) = 0
      have hmap_der : ((f.map (algebraMap R B)).derivative).map (B.val : B →+* L) =
          (f.map (algebraMap R L)).derivative := by
        simp only [← derivative_map, Polynomial.map_map]; rfl
      rw [← eval_map_apply (B.val : B →+* L), hmap_der]; exact h0
    have hκB_der : fbar.derivative.eval (residue B αB) = 0 := by
      rw [show fbar.derivative = (f.map (algebraMap R B)).derivative.map (residue B) by
        simp [fbar, derivative_map], eval_map_apply, hB_der, map_zero]
    exact hder0_κB (hαB_res ▸ hκB_der)
  have hα_int_K : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hα_root_fK : aeval α fK = 0 := by
    have hr := (mem_roots (hf.map (algebraMap R L)).ne_zero).mp hα_in_rts
    rwa [IsScalarTower.algebraMap_eq R K L, ← Polynomial.map_map, IsRoot.def, eval_map,
      ← aeval_def] at hr
  have hsep_α : IsSeparable K α := by
    rw [IsSeparable, separable_iff_derivative_ne_zero (minpoly.irreducible hα_int_K)]
    intro hder_min
    obtain ⟨q, hq⟩ := minpoly.dvd K α hα_root_fK
    have hmap_q := congrArg (fun p : K[X] ↦ (p.map (algebraMap K L)).derivative.eval α) hq
    have hfL_eq : fK.map (algebraMap K L) = f.map (algebraMap R L) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R K L]
    have hmin_der_L : ((minpoly K α).map (algebraMap K L)).derivative = 0 := by
      rw [derivative_map, hder_min, Polynomial.map_zero]
    rw [hfL_eq, Polynomial.map_mul, derivative_mul, hmin_der_L, zero_mul, zero_add,
      eval_mul, eval_map, ← aeval_def, minpoly.aeval K α, zero_mul] at hmap_q
    exact hder_α hmap_q
  let E : IntermediateField K L := IntermediateField.adjoin K {α}
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; exact hz ▸ hα_int_K
  have : Algebra.IsSeparable K E :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hsep_α
  let M : IntermediateField K L := IntermediateField.normalClosure K E L
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K E L
  have : IsGalois K M := IsGalois.normalClosure_of_isSeparable K E L
  let αM : M := ⟨α, IntermediateField.le_normalClosure E
    (IntermediateField.mem_adjoin_simple_self K α)⟩
  have hmap_root : ∀ (φ : L →ₐ[K] L) {z : L}, z ∈ rts → φ z ∈ rts := fun φ z hz ↦ by
    rw [mem_roots (hf.map _).ne_zero] at hz ⊢
    rw [IsScalarTower.algebraMap_eq R K L, ← Polynomial.map_map, IsRoot.def, eval_map,
      ← aeval_def] at hz ⊢
    rw [aeval_algHom_apply, hz, map_zero]
  have hαM_mem_bot : αM ∈ (⊥ : IntermediateField K M) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K M),
      IntermediateField.mem_fixedField_iff]
    intro σ _
    let τ : L ≃ₐ[K] L := AlgEquiv.liftNormal σ L
    have hτR : ∀ (ψ : L →ₐ[K] L) (r : R), ψ (algebraMap R L r) = algebraMap R L r := fun ψ r ↦ by
      rw [IsScalarTower.algebraMap_apply R K L, AlgHom.commutes]
    let τR : L ≃ₐ[R] L := AlgEquiv.ofCommutes (e := τ.toRingEquiv) (hτR τ.toAlgHom)
    let τR_symm : L ≃ₐ[R] L := AlgEquiv.ofCommutes (e := τ.symm.toRingEquiv) (hτR τ.symm.toAlgHom)
    have hB_le : B.map τR.toAlgHom ≤ B := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro y ⟨z, hz, rfl⟩
      exact Algebra.subset_adjoin (Multiset.mem_toFinset.mpr
        (hmap_root τ.toAlgHom (Multiset.mem_toFinset.mp hz)))
    have hB_le_symm : B.map τR_symm.toAlgHom ≤ B := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro y ⟨z, hz, rfl⟩
      exact Algebra.subset_adjoin (Multiset.mem_toFinset.mpr
        (hmap_root τ.symm.toAlgHom (Multiset.mem_toFinset.mp hz)))
    let τB : B ≃+* B :=
      { toFun := fun x ↦ ⟨τ x.val, hB_le ⟨x.val, x.property, rfl⟩⟩
        invFun := fun x ↦ ⟨τ.symm x.val, hB_le_symm ⟨x.val, x.property, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.val)
        right_inv := fun x ↦ Subtype.ext (τ.apply_symm_apply x.val)
        map_mul' := fun x y ↦ Subtype.ext (map_mul τ x.val y.val)
        map_add' := fun x y ↦ Subtype.ext (map_add τ x.val y.val) }
    have hτB_α_mem : τB αB ∈ maximalIdeal B := by
      have hα_max : αB ∈ maximalIdeal B := (residue_eq_zero_iff _).mp hαB_res
      rw [mem_maximalIdeal, mem_nonunits_iff] at hα_max ⊢
      exact fun hu ↦ hα_max (by simpa using hu.map τB.symm.toRingHom)
    have hτB_in_rtsB : τB αB ∈ rtsB := by
      have hτ_in_rts : (τB αB).val ∈ rts := hmap_root τ.toAlgHom hα_in_rts
      obtain ⟨βB, hβB, hβ_eq⟩ := Multiset.mem_map.mp (hmap_rtsB.symm ▸ hτ_in_rts)
      exact Subtype.ext hβ_eq ▸ hβB
    have hτB_eq : τB αB = αB :=
      hαB_unique (τB αB) hτB_in_rtsB ((residue_eq_zero_iff _).mpr hτB_α_mem)
    exact Subtype.ext
      ((AlgEquiv.liftNormal_commutes σ L αM).symm.trans (congrArg Subtype.val hτB_eq))
  obtain ⟨αK, hαK⟩ := IntermediateField.mem_bot.mp hαM_mem_bot
  have hαK_L : algebraMap K L αK = α := congrArg Subtype.val hαK
  have hαK_int : IsIntegral R αK := by
    have hα_int : IsIntegral R α := ⟨f, hf, by
      have hr := (mem_roots (hf.map (algebraMap R L)).ne_zero).mp hα_in_rts; rwa [← eval_map]⟩
    exact isIntegral_algebraMap_iff.mp (hαK_L ▸ hα_int)
  let A : Subalgebra R K := Algebra.adjoin R {αK}
  have : Module.Finite R A := .of_fg hαK_int.fg_adjoin_singleton
  have hAloc : IsLocalRing A := hg A
  have hA_le_B : A.map (IsScalarTower.toAlgHom R K L) ≤ B := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro y ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]; change algebraMap K L αK ∈ B; rw [hαK_L]; exact αB.property
  let ιAB : A →ₐ[R] B := (IsScalarTower.toAlgHom R K L).comp A.val |>.codRestrict B
    fun x ↦ hA_le_B ⟨x.val, x.property, rfl⟩
  let _ : Algebra A B := ιAB.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B :=
    have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' ιAB.comp_algebraMap.symm
    Algebra.IsIntegral.tower_top R
  let αA : A := ⟨αK, Algebra.subset_adjoin (Set.mem_singleton αK)⟩
  have hαA_max : αA ∈ maximalIdeal A := by
    rw [← Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal B), Ideal.mem_comap,
      show algebraMap A B αA = αB from Subtype.ext hαK_L]
    exact (residue_eq_zero_iff _).mp hαB_res
  have hf_αK : aeval αK f = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero, ← IsScalarTower.toAlgHom_apply R K L, ← aeval_algHom_apply,
      IsScalarTower.toAlgHom_apply, hαK_L]
    have hr := (mem_roots (hf.map (algebraMap R L)).ne_zero).mp hα_in_rts
    rwa [IsRoot.def, eval_map, ← aeval_def] at hr
  exact exists_isRoot_mem_maximalIdeal_of_adjoin_local hf0 hder hαK_int hf_αK hAloc hαA_max

/-- **Seven-way finite-algebra characterization of Henselian local domains.** Over a local integral
domain `R` in universe `u`, the five conditions of `henselianLocalRing_tfae` are also equivalent to
locality of `AdjoinRoot f` for every monic irreducible `f : R[X]` and to locality of every
module-finite `R`-algebra `S : Type u` that is an integral domain. -/
theorem henselianLocalRing_tfae_of_isDomain (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R] :
    List.TFAE
      [HenselianLocalRing R,
       ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
         ∃ (hfin : Finite (ConnectedComponents (PrimeSpectrum S))),
           let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum S)) :=
             have := hfin; inferInstance
           (∀ C : ConnectedComponents (PrimeSpectrum S),
             HenselianLocalRing (S ⧸ PrimeSpectrum.connectedComponentsIdeal C)) ∧
           Function.Bijective
             (AlgHom.pi fun C : ConnectedComponents (PrimeSpectrum S) ↦
               Ideal.Quotient.mkₐ R (PrimeSpectrum.connectedComponentsIdeal C)),
       ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
         ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, CommRing (A i)),
           (∀ i, IsLocalRing (A i)) ∧ Nonempty (S ≃+* ∀ i, A i),
       ∀ f : R[X], f.Monic → Nontrivial (AdjoinRoot f) →
         (∀ e : AdjoinRoot f, IsIdempotentElem e → e = 0 ∨ e = 1) →
         IsLocalRing (AdjoinRoot f),
       ∀ f : R[X], f.IsMonicIndecomposable → IsLocalRing (AdjoinRoot f),
       ∀ f : R[X], f.Monic → Irreducible f → IsLocalRing (AdjoinRoot f),
       ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] [IsDomain S],
         IsLocalRing S] := by
  have h5 := henselianLocalRing_tfae R
  tfae_have 1 ↔ 2 := h5.out 1 2 (by simp) (by simp)
  tfae_have 1 ↔ 3 := h5.out 1 3 (by simp) (by simp)
  tfae_have 1 ↔ 4 := h5.out 1 4 (by simp) (by simp)
  tfae_have 1 ↔ 5 := h5.out 1 5 (by simp) (by simp)
  tfae_have 5 → 6 := fun h f hf hirr ↦ h f (hf.isMonicIndecomposable_iff_irreducible.mpr hirr)
  tfae_have 6 → 1 := henselianLocalRing_of_forall_isLocalRing_adjoinRoot_irreducible
  tfae_have 1 → 7 := fun hR S _ _ _ _ ↦ by
    let _ := hR; exact TauCeti.isLocalRing_of_isDomain_of_isIntegral_of_henselianRing R S
  tfae_have 7 → 1 := henselianLocalRing_of_forall_finite_isDomain_isLocalRing
  tfae_finish

end FiniteAlgebraTFAE

end TauCeti.HenselianLocalRing
