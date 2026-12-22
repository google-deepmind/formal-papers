module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.RepresentationTheory.SU2.UnitaryRigidity

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Real.Irrational

/-!
# Klein's Classification of Finite Subgroups of `unitary ℍ[ℝ]` and `SU(2)`

Proves Klein's ADE classification of finite subgroups of `unitary ℍ[ℝ]` and `SU(2)`
(`Quaternion.KleinSubgroupType`, `Quaternion.eq_bot_or_exists_conj_finiteSubgroup_unitary`,
`Quaternion.exists_conj_eq_toUnitarySubgroup`,
`Matrix.eq_bot_or_exists_conj_finiteSubgroup_specialUnitaryGroup`,
`Matrix.exists_conj_eq_toSpecialUnitarySubgroup`), building on the unitary trick, cyclic rigidity,
`N(Q₈) = O*`, and the double cover `unitSphereRotHom` in
`PaperLib.RepresentationTheory.SU2.UnitaryRigidity`. All results are proved under standard Lean
axioms. References: Klein (1884, Ch. I); Conway–Smith (2003, §§3.3, 4.1–4.3, 6.5).
-/

public section
open scoped Real Quaternion
open MulAction Subgroup

namespace Quaternion
section KleinInternal
private abbrev UQ := unitary ℍ[ℝ]

private noncomputable abbrev Q8 := binaryDihedralUnitarySubgroup 2

private noncomputable abbrev Tst := binaryTetrahedralSubgroup

private noncomputable abbrev Ost := binaryOctahedralSubgroup

private noncomputable abbrev Ist := binaryIcosahedralSubgroup

private noncomputable abbrev octG := octahedralGen

private noncomputable abbrev icoG := icosahedralGen

private noncomputable abbrev cycU := cyclicUnitarySubgroup

private noncomputable abbrev cycG := cyclicUnitaryGenerator

private noncomputable abbrev rot2 := binaryDihedralUnitaryRotation

private abbrev S2 := {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}

private noncomputable abbrev rotSp := unitSphereRotHom

private noncomputable abbrev rotH (Γ : Subgroup UQ) := Γ.map unitSphereRotHom

private abbrev conjG (Γ : Subgroup UQ) (u : UQ) := Γ.map (MulAut.conj u).toMonoidHom

private abbrev anti := unitSphereAntipode

private lemma unitary_normSq (q : UQ) : normSq (q : ℍ[ℝ]) = 1 :=
  (mem_unitary_iff_normSq_eq_one _).mp q.property

private lemma unitary_conj_val (u q : UQ) :
    ((u * q * u⁻¹ : UQ) : ℍ[ℝ]) = (u : ℍ[ℝ]) * (q : ℍ[ℝ]) * star (u : ℍ[ℝ]) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

private lemma re_conj_unitary (v u : UQ) : ((v * u * v⁻¹ : UQ) : ℍ[ℝ]).re = (u : ℍ[ℝ]).re := by
  rw [unitary_conj_val, show ((v : ℍ[ℝ]) * (u : ℍ[ℝ]) * star (v : ℍ[ℝ])).re =
    (u : ℍ[ℝ]).re * normSq (v : ℍ[ℝ]) by simp [normSq_def']; ring, unitary_normSq v, mul_one]

private lemma card_map_conj {G : Type*} [Group G] (K : Subgroup G) (u : G) :
    Nat.card (K.map (MulAut.conj u).toMonoidHom) = Nat.card K :=
  Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj u) K).toEquiv.symm

private lemma unitI_mem_Q8 : unitI ∈ Q8 :=
  (show unitI = rot2 2 by ext <;> simp) ▸ binaryDihedralUnitaryRotation_mem 2

private lemma unitK_mem_Q8 : unitK ∈ Q8 :=
  (show unitK = unitI * unitJ by ext <;> simp) ▸
    mul_mem unitI_mem_Q8 (unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma conj_neg_unitary (w x : UQ) : w * (-x) * w⁻¹ = -(w * x * w⁻¹) :=
  Subtype.ext (by simp [Unitary.coe_neg])

private lemma conj_Q8_mem_normalizer {s : UQ} (hI : s * unitI * s⁻¹ ∈ Q8)
    (hJ : s * unitJ * s⁻¹ ∈ Q8) : s ∈ Subgroup.normalizer (Q8 : Set UQ) := by
  have hm : Q8.map (MulAut.conj s).toMonoidHom ≤ Q8 := Subgroup.map_le_iff_le_comap.mpr (by
    conv_lhs => rw [show Q8 = Subgroup.closure {rot2 2, unitJ} from
      binaryDihedralUnitarySubgroup_eq_closure 2]
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      show rot2 2 = unitI by ext <;> simp]; exact ⟨hI, hJ⟩)
  have heq := Subgroup.eq_of_le_of_card_ge hm (by rw [card_map_conj])
  refine Subgroup.mem_normalizer_iff.mpr fun q ↦ ⟨fun hq ↦ heq ▸ ⟨q, hq, rfl⟩, fun hq ↦ ?_⟩
  obtain ⟨r, hr, hrq⟩ := heq.symm ▸ hq; exact (MulAut.conj s).injective hrq ▸ hr

private lemma comm_of_sq {G : Type*} [Group G] (hs : ∀ x : G, x ^ 2 = 1) (a b : G) :
    a * b = b * a := by
  have hi (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs x)
  rw [← hi (a * b), mul_inv_rev, hi a, hi b]

private lemma kleins_diophantine_equation {n s : ℕ} {r : Fin s → ℕ}
    (hn : 2 ≤ n) (hr : ∀ i, 2 ≤ r i) (hdvd : ∀ i, r i ∣ n)
    (heq : 2 * (n - 1) = ∑ i : Fin s, (n - n / r i)) :
    (s = 2 ∧ ∀ i, r i = n) ∨ (s = 3 ∧ ∃ a b c : Fin s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((r a = 2 ∧ r b = 2 ∧ 2 ≤ r c ∧ n = 2 * r c) ∨ (r a = 2 ∧ r b = 3 ∧ r c = 3 ∧ n = 12) ∨
       (r a = 2 ∧ r b = 3 ∧ r c = 4 ∧ n = 24) ∨ (r a = 2 ∧ r b = 3 ∧ r c = 5 ∧ n = 60))) := by
  have hlt (i : Fin s) : n - n / r i < n := by
    have := hr i; have := Nat.div_pos (Nat.le_of_dvd (by omega) (hdvd i)) (by omega); omega
  have hsg (k : ℕ) (hk : 0 < k) (hrk : ∀ i, k ≤ r i) :
      s * (n - n / k) ≤ ∑ i : Fin s, (n - n / r i) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      show n - n / k ≤ n - n / r i by have := @Nat.div_le_div_left k (r i) n (hrk i) hk; omega
  have hs3 : s ≤ 3 := by
    by_contra! hge; by_cases hne : Even n
    · have := (Nat.mul_le_mul_right (n - n / 2) hge).trans (hsg 2 (by omega) hr)
      rcases hne with ⟨k, rfl⟩; omega
    · have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hne)
      have := (Nat.mul_le_mul_right (n - n / 3) hge).trans (hsg 3 (by omega) fun i ↦ by
        have := hr i; have : r i ≠ 2 := fun h2 ↦ by have : 2 ∣ n := h2 ▸ hdvd i; omega
        omega)
      have := Nat.mul_div_le n 3; omega
  have hs2 : 2 ≤ s := by
    by_contra! hlt_s
    have := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.le_sub_one_of_lt (hlt i)).trans
      (by simpa using Nat.mul_le_mul_right (n - 1) (by omega : s ≤ 1))
    omega
  rcases (by omega : s = 2 ∨ s = 3) with rfl | rfl
  · left; refine ⟨rfl, fun i ↦ ?_⟩; rw [Fin.sum_univ_two] at heq; have := hlt 0; have := hlt 1
    fin_cases i <;> [simpa [show n / r 0 = 1 by omega] using Nat.mul_div_cancel' (hdvd 0);
      simpa [show n / r 1 = 1 by omega] using Nat.mul_div_cancel' (hdvd 1)]
  · right; refine ⟨rfl, ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, hle1, hle2⟩ :
        ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a ≤ r b ∧ r b ≤ r c := by
      by_cases h01 : r 0 ≤ r 1 <;> by_cases h12 : r 1 ≤ r 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
      · exact if h02 : r 0 ≤ r 2 then ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
          else ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
      · exact if h02 : r 0 ≤ r 2 then ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
          else ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩
    refine ⟨a, b, c, hab, hac, hbc, ?_⟩
    rw [show ∑ i : Fin 3, (n - n / r i) = (n - n / r a) + (n - n / r b) + (n - n / r c) by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Fin.sum_univ_three] <;> ring] at heq
    let qa := n / r a; let qb := n / r b; let qc := n / r c
    have hqa := Nat.mul_div_cancel' (hdvd a); have hqb := Nat.mul_div_cancel' (hdvd b)
    have hqc := Nat.mul_div_cancel' (hdvd c); have := Nat.div_le_self n (r a)
    have := Nat.div_le_self n (r b); have := Nat.div_le_self n (r c)
    have hsumq : qa + qb + qc = n + 2 := by dsimp [qa, qb, qc]; omega
    have hm (k m q : ℕ) (hkm : k ≤ m) (hmq : m * q = n) : k * q ≤ n :=
      (Nat.mul_le_mul_right q hkm).trans (le_of_eq hmq)
    have hra2 : r a = 2 := by
      have := hr a; by_contra hne
      have := hm 3 (r a) qa (by omega) hqa; have := hm 3 (r b) qb (by omega) hqb
      have := hm 3 (r c) qc (by omega) hqc; omega
    have h2qa : 2 * qa = n := hra2 ▸ hqa
    by_cases hrb2 : r b = 2
    · left; have h2qb : 2 * qb = n := hrb2 ▸ hqb
      have hqc2 : qc = 2 := by dsimp [qa, qb, qc] at *; omega
      exact ⟨hra2, hrb2, hr c, by rw [← hqc]; change r c * qc = 2 * r c; rw [hqc2, mul_comm]⟩
    · have hrb3 : r b = 3 := by
        have := hr b; by_contra hne
        have := hm 4 (r b) qb (by omega) hqb; have := hm 4 (r c) qc (by omega) hqc; omega
      have h3qb : 3 * qb = n := hrb3 ▸ hqb
      have hrc6 : r c < 6 := by by_contra! hge; have := hm 6 (r c) qc hge hqc; omega
      rcases (by omega : r c = 3 ∨ r c = 4 ∨ r c = 5) with hrc | hrc | hrc
      · have : 3 * qc = n := hrc ▸ hqc; exact .inr (.inl ⟨hra2, hrb3, hrc, by omega⟩)
      · have : 4 * qc = n := hrc ▸ hqc; exact .inr (.inr (.inl ⟨hra2, hrb3, hrc, by omega⟩))
      · have : 5 * qc = n := hrc ▸ hqc; exact .inr (.inr (.inr ⟨hra2, hrb3, hrc, by omega⟩))

private lemma card_sylow_of_dvd {G : Type*} [Group G] [Finite G] {p k m : ℕ} [Fact (Nat.Prime p)]
    (hm : ¬p ∣ m) (hc : Nat.card G = p ^ k * m) (Q : Sylow p G) :
    Nat.card (Q : Subgroup G) = p ^ k := by
  have hp : Nat.Prime p := Fact.out
  rw [Sylow.card_eq_multiplicity]
  congr 1
  rw [hc, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (fun (h0 : m = 0) ↦ hm (h0 ▸ dvd_zero p)), add_apply, hp.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma fixed_poles_of_mem_map {Γ : Subgroup UQ} {h : rotH Γ} (hh : h ≠ 1) :
    ∃ N : S2, ∀ q : S2, (h • q : S2) = q ↔ q = N ∨ q = anti N := by
  obtain ⟨u, _, hu⟩ := h.property
  obtain ⟨N, hN⟩ := exists_fixed_poles_unitSphereRotHom (q := u)
    (fun h1 ↦ hh (Subtype.ext (by rw [← hu, h1, map_one]; rfl)))
    (fun hm1 ↦ hh (Subtype.ext (by
      rw [← hu, hm1]; exact MonoidHom.mem_ker.mp (mem_ker_unitSphereRotHom.mpr (.inr rfl)))))
  exact ⟨N, fun q ↦ by change h.val q = q ↔ _; rw [← hu]; exact hN q⟩

private lemma finite_map {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G)
    [Finite K] : Finite (K.map f) := Finite.of_surjective _ (f.subgroupMap_surjective K)

private lemma orderOf_prime_ne1 {G : Type*} [Group G] {p : ℕ} (hp : Nat.Prime p)
    {x : G} (hx1 : x ≠ 1) (hd : orderOf x ∣ p) : orderOf x = p :=
  (hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt orderOf_eq_one_iff.mp hx1)

private lemma orderOf_sub_prime {G : Type*} [Group G] {K : Subgroup G} {p : ℕ}
    (hp : Nat.Prime p) (hc : Nat.card K = p) {x : K} (hx : x ≠ 1) : orderOf x.val = p :=
  Subgroup.orderOf_mk x.val x.property ▸ orderOf_prime_ne1 hp hx (hc ▸ orderOf_dvd_natCard x)

private lemma exists_pow_lt_zpowers {G : Type*} [Group G] {g x : G} (hp : 0 < orderOf g)
    (hx : x ∈ Subgroup.zpowers g) : ∃ m < orderOf g, g ^ m = x := by
  obtain ⟨k, hk⟩ : x ∈ (Submonoid.powers g : Set G) :=
    (orderOf_pos_iff.mp hp).powers_eq_zpowers.symm ▸ hx
  exact ⟨k % orderOf g, Nat.mod_lt k hp, by rw [pow_mod_orderOf]; exact hk⟩

private lemma pole_orbit_diophantine (Γ : Subgroup UQ) [Finite Γ] :
    ∃ (s : ℕ) (p : Fin s → S2), (∀ i, 2 ≤ Nat.card (stabilizer (rotH Γ) (p i))) ∧
      (∀ i, Nat.card (stabilizer (rotH Γ) (p i)) ∣ Nat.card (rotH Γ)) ∧
      2 * (Nat.card (rotH Γ) - 1) = ∑ i : Fin s,
        (Nat.card (rotH Γ) - Nat.card (rotH Γ) / Nat.card (stabilizer (rotH Γ) (p i))) ∧
      (∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
        ∃ i : Fin s, ∃ g : rotH Γ, g • p i = q) := by
  classical
  let H := rotH Γ; have _ := finite_map rotSp Γ; let _ := Fintype.ofFinite H; set n := Nat.card H
  have hn_eq : Fintype.card H = n := (Nat.card_eq_fintype_card (α := H)).symm
  let Pset : Set S2 := {q | ∃ h : H, h ≠ 1 ∧ (h • q : S2) = q}
  have hPf : Pset.Finite := (Set.finite_iUnion fun h : {h : H // h ≠ 1} ↦
      ((Set.finite_singleton (Classical.choose (fixed_poles_of_mem_map h.property))).insert
        (anti (Classical.choose (fixed_poles_of_mem_map h.property))))).subset fun q ⟨h, hh, hf⟩ ↦
    Set.mem_iUnion.mpr ⟨⟨h, hh⟩, (Classical.choose_spec (fixed_poles_of_mem_map hh) q).mp hf |>.elim
      (fun h1 ↦ Set.mem_insert_iff.mpr (.inr h1)) (fun h2 ↦ Set.mem_insert_iff.mpr (.inl h2))⟩
  let _ : Fintype Pset := hPf.fintype
  let instAct : MulAction H Pset :=
    { smul := fun g q ↦ ⟨g • q.val, let ⟨h, hh, hf⟩ := q.property; ⟨g * h * g⁻¹, fun h1 ↦ hh
        ((MulAut.conj g).injective (by simpa using h1)),
        by rw [mul_smul, mul_smul, inv_smul_smul, hf]⟩⟩
      one_smul := fun q ↦ Subtype.ext (one_smul H q.val)
      mul_smul := fun g₁ g₂ q ↦ Subtype.ext (mul_smul g₁ g₂ q.val) }
  let Ω := MulAction.orbitRel.Quotient H Pset; let _ := Quotient.fintype (MulAction.orbitRel H Pset)
  set s := Fintype.card Ω; let eΩ : Fin s ≃ Ω := (Fintype.equivFin Ω).symm
  let pP : Fin s → Pset := fun i ↦ (eΩ i).out; let p : Fin s → S2 := fun i ↦ (pP i).val
  have hr2 (i : Fin s) : 2 ≤ Nat.card (stabilizer H (p i)) := by
    rcases (pP i).property with ⟨h, hh, hf⟩
    have : Nontrivial (stabilizer H (p i)) := ⟨⟨⟨h, hf⟩, 1, fun h1 ↦ hh (congrArg Subtype.val h1)⟩⟩
    exact Nat.lt_of_le_of_ne Nat.card_pos fun h1 ↦
      not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h1.symm).1 this
  have hrd (i : Fin s) : Nat.card (stabilizer H (p i)) ∣ n :=
    (Subgroup.card_dvd_of_le (le_top : stabilizer H (p i) ≤ ⊤)).trans (by simp [n])
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := H) (X := Pset)
  have hfx1 : Fintype.card (fixedBy Pset (1 : H)) = Fintype.card Pset := by
    rw [Fintype.card_of_subtype Finset.univ (fun _ ↦ by simp)]; exact Finset.card_univ
  have hfxn (h : H) (hh : h ≠ 1) : Fintype.card (fixedBy Pset h) = 2 := by
    obtain ⟨N, hN⟩ := fixed_poles_of_mem_map hh
    rw [Fintype.card_of_subtype ({⟨N, ⟨h, hh, (hN N).mpr (.inl rfl)⟩⟩,
        ⟨anti N, ⟨h, hh, (hN (anti N)).mpr (.inr rfl)⟩⟩} : Finset Pset) fun x ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, MulAction.mem_fixedBy]
      exact ⟨fun hx ↦ Subtype.ext ((hN x.val).mpr
          (hx.imp (congrArg Subtype.val) (congrArg Subtype.val))),
        fun hx ↦ ((hN x.val).mp (congrArg Subtype.val hx)).imp Subtype.ext Subtype.ext⟩]
    exact Finset.card_pair fun hEq ↦ unitSphereAntipode_ne N (congrArg Subtype.val hEq)
  have hlhs : ∑ g : H, Fintype.card (fixedBy Pset g) = Fintype.card Pset + 2 * (n - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)), hfx1,
      Finset.sum_congr rfl (fun h hh ↦ hfxn h (Finset.ne_of_mem_erase hh)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn_eq, smul_eq_mul]; omega
  have horb : Fintype.card Pset = ∑ i : Fin s, n / Nat.card (stabilizer H (p i)) := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H Pset),
      Fintype.card_sigma, ← Equiv.sum_comp eΩ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hst : stabilizer H ((eΩ i).out : Pset) = stabilizer H (p i) := by
      ext g; exact Subtype.ext_iff
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer H ((eΩ i).out : Pset))
    rw [Nat.card_eq_fintype_card (α := H ⧸ stabilizer H ((eΩ i).out : Pset))] at hq
    exact Nat.eq_div_of_mul_eq_left (by linarith [hr2 i]) (by simpa [hst, n] using hq.symm)
  have hdioph : 2 * (n - 1) = ∑ i : Fin s, (n - n / Nat.card (stabilizer H (p i))) := by
    change ∑ g : H, Fintype.card (fixedBy Pset g) = s * Fintype.card H at hburn
    rw [hlhs, horb, hn_eq] at hburn
    have : ∑ i : Fin s, (n - n / Nat.card (stabilizer H (p i))) +
        ∑ i : Fin s, (n / Nat.card (stabilizer H (p i))) = s * n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl
        (fun i _ ↦ Nat.sub_add_cancel (Nat.div_le_self _ _)), Finset.sum_const, Finset.card_fin,
        smul_eq_mul]
    omega
  refine ⟨s, p, hr2, hrd, hdioph, fun q hq ↦ ?_⟩
  let qP : Pset := ⟨q, hq⟩; let i : Fin s := eΩ.symm (Quotient.mk'' qP)
  obtain ⟨g, hg⟩ := Quotient.exact' (show (Quotient.mk'' qP : Ω) = Quotient.mk'' (pP i) by
    dsimp [pP, i]; rw [eΩ.apply_symm_apply, Quotient.out_eq'])
  exact ⟨i, g, congrArg Subtype.val hg⟩

private lemma fin3_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    i = a ∨ i = b ∨ i = c := by decide +revert

private lemma eq_of_fin3_ne {a b c i : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f : Fin 3 → ℕ} (hb : f i ≠ f b) (hc : f i ≠ f c) : i = a := by
  rcases fin3_eq hab hac hbc i with rfl | rfl | rfl <;> simp_all

private lemma card_stab_smul {G α : Type*} [Group G] [MulAction G α] (g : G) (x : α) :
    Nat.card (stabilizer G (g • x)) = Nat.card (stabilizer G x) := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]; exact card_map_conj _ g

private lemma exists_ne1_card {G : Type*} [Group G] (h : 2 ≤ Nat.card G) : ∃ x : G, x ≠ 1 := by
  by_contra hall; push Not at hall; have : Unique G := ⟨⟨1⟩, hall⟩
  have := Nat.card_unique (α := G); omega

private lemma card2_eq {α : Type*} [Finite α] (hc : Nat.card α = 2) (a b x : α) (hab : a ≠ b) :
    x = a ∨ x = b := by
  by_contra! h; let _ := Fintype.ofFinite α
  have hle := Fintype.card_le_of_injective (fun t : Fin 3 ↦ ![a, b, x] t) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc] at hle; omega

private lemma orderOf_stab_ne1 {Γ : Subgroup UQ} {s : ℕ} {p : Fin s → S2}
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin s, ∃ g : rotH Γ, g • p i = q)
    (h : rotH Γ) (hh : h ≠ 1) : ∃ i : Fin s, orderOf h ∣ Nat.card (stabilizer (rotH Γ) (p i)) := by
  obtain ⟨N, hN⟩ := fixed_poles_of_mem_map hh
  have hfx : (h • N : S2) = N := (hN N).mpr (.inl rfl)
  obtain ⟨i, g, hg⟩ := horb N ⟨h, hh, hfx⟩
  have hm : g⁻¹ * h * g ∈ stabilizer (rotH Γ) (p i) := by
    change ((g⁻¹ * h * g : rotH Γ) • p i : S2) = p i
    rw [mul_smul, mul_smul, hg, hfx, inv_smul_eq_iff, hg]
  have ho : orderOf (⟨g⁻¹ * h * g, hm⟩ : stabilizer (rotH Γ) (p i)) = orderOf h := by
    rw [Subgroup.orderOf_mk, show g⁻¹ * h * g = MulAut.conj g⁻¹ h by simp, MulEquiv.orderOf_eq]
  exact ⟨i, ho ▸ orderOf_dvd_natCard _⟩

private lemma orderOf_stab_cases {Γ : Subgroup UQ} [Finite Γ] {p : Fin 3 → S2} {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin 3, ∃ g : rotH Γ, g • p i = q) (h : rotH Γ) :
    h = 1 ∨ 2 ≤ orderOf h ∧ (orderOf h ∣ Nat.card (stabilizer (rotH Γ) (p a)) ∨
      orderOf h ∣ Nat.card (stabilizer (rotH Γ) (p b)) ∨
      orderOf h ∣ Nat.card (stabilizer (rotH Γ) (p c))) := by
  have _ := finite_map rotSp Γ; by_cases hh1 : h = 1; · exact .inl hh1
  obtain ⟨i, hd⟩ := orderOf_stab_ne1 horb h hh1
  have := orderOf_pos h; have := mt orderOf_eq_one_iff.mp hh1; refine .inr ⟨by omega, ?_⟩
  rcases fin3_eq hab hac hbc i with rfl | rfl | rfl
  exacts [.inl hd, .inr (.inl hd), .inr (.inr hd)]

private lemma toPerm_ker_bounds {H : Type*} [Group H] [Finite H] (P : Subgroup H)
    (hi : P.index = 3) : let ψ := MulAction.toPermHom H (H ⧸ P)
    ψ.ker ≤ P ∧ Nat.card H ≤ 6 * Nat.card ψ.ker ∧ Nat.card ψ.ker ∣ Nat.card P := by
  classical
  intro ψ
  have hle : ψ.ker ≤ P := fun h hh ↦ by
    simpa using QuotientGroup.eq.mp
      (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hh) (QuotientGroup.mk (1 : H))).symm
  have hP : Nat.card (Equiv.Perm (H ⧸ P)) = 6 := by
    let _ := Fintype.ofFinite (H ⧸ P); let _ := Classical.decEq (H ⧸ P)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    change P.index.factorial = 6; rw [hi]; rfl
  have hq := ψ.ker.index_mul_card
  have hle6 : ψ.ker.index ≤ 6 := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
    exact hP ▸ Subgroup.card_le_card_group ψ.range
  exact ⟨hle, by nlinarith, Subgroup.card_dvd_of_le hle⟩

private lemma exists_conj_dihedral_case (Γ : Subgroup UQ) [Finite Γ] {p : Fin 3 → S2}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : Nat.card (stabilizer (rotH Γ) (p a)) = 2)
    (hrb : Nat.card (stabilizer (rotH Γ) (p b)) = 2)
    (hrc : 2 ≤ Nat.card (stabilizer (rotH Γ) (p c)))
    (hn : Nat.card (rotH Γ) = 2 * Nat.card (stabilizer (rotH Γ) (p c)))
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin 3, ∃ g : rotH Γ, g • p i = q) :
    ∃ (q : ℕ) (_ : NeZero q) (u : UQ), 2 ≤ q ∧ conjG Γ u = binaryDihedralUnitarySubgroup q := by
  let H := rotH Γ; set q := Nat.card (stabilizer H (p c)); have hq0 : NeZero q := ⟨by omega⟩
  have hm1 : (-1 : UQ) ∈ Γ :=
    neg_one_mem_of_even_natCard_map_unitSphereRotHom ⟨q, by rw [hn]; ring⟩
  have hΓ : Nat.card Γ = 4 * q := by
    rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1]; change 2 * Nat.card H = 4 * q
    rw [hn]; ring
  by_cases hq2 : q = 2
  · obtain ⟨v, hv⟩ := exists_conj_Q8_of_card_eight Γ (by rw [hΓ, hq2]) fun u hu ↦ by
      have hsq : rotSp u ^ 2 = 1 := by
        let huH : H := ⟨rotSp u, u, hu, rfl⟩
        by_cases h1 : huH = 1
        · rw [show rotSp u = 1 from congrArg Subtype.val h1, one_pow]
        · obtain ⟨i, hd⟩ := orderOf_stab_ne1 horb huH h1
          have hri : Nat.card (stabilizer H (p i)) = 2 := by
            rcases fin3_eq hab hac hbc i with rfl | rfl | rfl; exacts [hra, hrb, hq2]
          exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp (hri ▸ hd) : huH ^ 2 = 1)
      rcases mem_ker_unitSphereRotHom.mp (MonoidHom.mem_ker.mpr (by rwa [map_pow])) with h | h <;>
        [rw [show u ^ 4 = (u ^ 2) ^ 2 by rw [← pow_mul], h, one_pow];
          (rw [show u ^ 4 = (u ^ 2) ^ 2 by rw [← pow_mul], h]; ext <;> simp [sq])]
    exact ⟨2, inferInstance, v, le_rfl, hv⟩
  · have ha (h : H) (y : S2) : (h • anti y : S2) = anti (h • y) := by
      obtain ⟨g, _, hg⟩ := h.property; change h.val (anti y) = anti (h.val y)
      rw [← hg]; exact unitSphereRotHom_antipode g y
    have hsa : stabilizer H (anti (p c)) = stabilizer H (p c) := by
      ext h; change (h • anti (p c) : S2) = anti (p c) ↔ (h • p c : S2) = p c
      rw [ha]; exact ⟨fun s ↦ by
        have := congrArg anti s
        simpa only [unitSphereAntipode_involutive] using this, congrArg anti⟩
    obtain ⟨h₀, hh0⟩ := exists_ne1_card (G := stabilizer H (p c)) hrc
    obtain ⟨i, g₀, hg₀⟩ := horb (anti (p c)) ⟨h₀.val, fun h1 ↦ hh0 (Subtype.ext h1),
      by rw [ha, show (h₀.val • p c : S2) = p c from h₀.property]⟩
    have hic : i = c := eq_of_fin3_ne hac.symm hbc.symm hab
      (f := fun k ↦ Nat.card (stabilizer H (p k)))
      (by rw [← card_stab_smul g₀ (p i), hg₀, hsa, hra]; omega)
      (by rw [← card_stab_smul g₀ (p i), hg₀, hsa, hrb]; omega)
    rw [hic] at hg₀; obtain ⟨u₀, hu₀, hu0⟩ := g₀.property
    have hpr (g) (hg : g ∈ Γ) : rotSp g (p c) = p c ∨ rotSp g (p c) = anti (p c) := by
      let S := stabilizer H (p c)
      have hq2' : Nat.card (H ⧸ S) = 2 := by
        have := S.index_mul_card; rw [hn, Subgroup.index] at this; nlinarith
      have _ := Nat.finite_of_card_ne_zero (by omega : Nat.card (H ⧸ S) ≠ 0)
      have hne : (QuotientGroup.mk 1 : H ⧸ S) ≠ QuotientGroup.mk g₀ := fun h ↦
        unitSphereAntipode_ne (p c) <|
          ((by simpa [S, MulAction.mem_stabilizer_iff] using QuotientGroup.eq.mp h :
            (g₀ • p c : S2) = p c).symm.trans hg₀)
      rcases card2_eq hq2' _ _ (QuotientGroup.mk ⟨rotSp g, g, hg, rfl⟩) hne with h1 | h2
      · exact .inl (by
          simpa [S, MulAction.mem_stabilizer_iff, Subgroup.smul_def] using
            QuotientGroup.eq.mp h1.symm)
      · right
        have h2' : ((g₀⁻¹ * ⟨rotSp g, g, hg, rfl⟩ : H) • p c : S2) = p c :=
          MulAction.mem_stabilizer_iff.mp (QuotientGroup.eq.mp h2.symm)
        rwa [mul_smul, inv_smul_eq_iff, hg₀] at h2'
    obtain ⟨u, hu⟩ := exists_conj_binaryDihedralUnitarySubgroup_of_antipodal_orbit Γ hΓ (p c)
      hpr ⟨u₀, hu₀, hu0 ▸ hg₀⟩
    exact ⟨q, hq0, u, by omega, hu⟩

private lemma exists_conj_tetrahedral_case (Γ : Subgroup UQ) [Finite Γ] {p : Fin 3 → S2}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : Nat.card (stabilizer (rotH Γ) (p a)) = 2)
    (hrb : Nat.card (stabilizer (rotH Γ) (p b)) = 3)
    (hrc : Nat.card (stabilizer (rotH Γ) (p c)) = 3) (hn : Nat.card (rotH Γ) = 12)
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin 3, ∃ g : rotH Γ, g • p i = q) :
    ∃ u : UQ, conjG Γ u = Tst := by
  classical
  let H := rotH Γ; have _ := finite_map rotSp Γ
  have hm1 : (-1 : UQ) ∈ Γ := neg_one_mem_of_even_natCard_map_unitSphereRotHom ⟨6, by rw [hn]⟩
  have hΓ : Nat.card Γ = 24 := by
    rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1, hn]
  have hord (h : H) : orderOf h = 1 ∨ orderOf h = 2 ∨ orderOf h = 3 := by
    rcases orderOf_stab_cases hab hac hbc horb h with rfl | ⟨_, hd | hd | hd⟩
    · simp
    · have := Nat.le_of_dvd (by decide) (hra ▸ hd); omega
    · have := Nat.le_of_dvd (by decide) (hrb ▸ hd); interval_cases orderOf h <;> omega
    · have := Nat.le_of_dvd (by decide) (hrc ▸ hd); interval_cases orderOf h <;> omega
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P₂, hP2⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 2 (n := 2) (by rw [hn]; decide)
  change Nat.card P₂ = 4 at hP2
  have hi : P₂.index = 3 := by have := P₂.index_mul_card; rw [hP2, hn] at this; omega
  obtain ⟨_, hge2, hd4⟩ := toPerm_ker_bounds P₂ hi; let ψ := MulAction.toPermHom H (H ⧸ P₂)
  change Nat.card H ≤ 6 * Nat.card ψ.ker at hge2; change Nat.card ψ.ker ∣ Nat.card P₂ at hd4
  rw [hn] at hge2; rw [hP2] at hd4
  have hker4 : Nat.card ψ.ker = 4 := by
    rcases hd4 with ⟨k, hm⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> try omega
    exfalso; have hk : Nat.card ψ.ker = 2 := by omega
    obtain ⟨z, hz1⟩ := exists_ne1_card (G := ψ.ker) (by omega)
    have hzc (g : H) : z.val * g = g * z.val := by
      let w : ψ.ker := ⟨g * z.val * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem z.val z.property g⟩
      have hw1 : w ≠ 1 := fun h1 ↦ hz1 (Subtype.ext (by
        rw [show z.val = g⁻¹ * w.val * g by dsimp [w]; group]; simp [h1]))
      have hwz := congrArg Subtype.val ((card2_eq hk 1 z w hz1.symm).resolve_left hw1)
      nth_rw 1 [← hwz]; dsimp [w]; group
    obtain ⟨g₃, _⟩ := exists_prime_orderOf_dvd_card' (G := stabilizer H (p b)) 3 (by rw [hrb])
    have hg3 : orderOf g₃.val = 3 := by rwa [← Subgroup.orderOf_mk]
    have hz2 := orderOf_sub_prime Nat.prime_two hk hz1
    have h6 : orderOf (z.val * g₃.val) = 6 := by
      simpa [hz2, hg3] using (Commute.orderOf_mul_eq_mul_orderOf_of_coprime
        (hzc g₃.val) (by rw [hz2, hg3]; decide))
    rcases hord (z.val * g₃.val) with h1 | h2 | h3 <;> omega
  have hksq (x : H) (hx : x ∈ ψ.ker) : x ^ 2 = 1 := by
    rcases hord x with h1 | h2 | h3
    · rw [orderOf_eq_one_iff.mp h1, one_pow]
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h2])
    · have := hker4 ▸ orderOf_dvd_natCard (⟨x, hx⟩ : ψ.ker); rw [Subgroup.orderOf_mk, h3] at this
      omega
  obtain ⟨u, hQ, hO⟩ :=
    exists_conj_le_binaryOctahedral_of_normal_kleinFour Γ hm1 ψ.ker hker4 hksq
  have _ := finite_map (MulAut.conj u).toMonoidHom Γ
  exact ⟨u, eq_binaryTetrahedralSubgroup_of_card_twentyFour _ hQ hO (hΓ ▸ card_map_conj Γ u)⟩

private lemma exists_conj_octahedral_case (Γ : Subgroup UQ) [Finite Γ] {p : Fin 3 → S2}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : Nat.card (stabilizer (rotH Γ) (p a)) = 2)
    (hrb : Nat.card (stabilizer (rotH Γ) (p b)) = 3)
    (hrc : Nat.card (stabilizer (rotH Γ) (p c)) = 4) (hn : Nat.card (rotH Γ) = 24)
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin 3, ∃ g : rotH Γ, g • p i = q) :
    ∃ u : UQ, conjG Γ u = Ost := by
  classical
  let H := rotH Γ; have _ := finite_map rotSp Γ; let _ := Fintype.ofFinite H
  have hm1 : (-1 : UQ) ∈ Γ := neg_one_mem_of_even_natCard_map_unitSphereRotHom ⟨12, by rw [hn]⟩
  have hΓ : Nat.card Γ = 48 := by
    rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1, hn]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P₂, hP2⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 2 (n := 3) (by rw [hn]; decide)
  change Nat.card P₂ = 8 at hP2
  have hi : P₂.index = 3 := by have := P₂.index_mul_card; rw [hP2, hn] at this; omega
  obtain ⟨hleP, hge4, hd8⟩ := toPerm_ker_bounds P₂ hi; let ψ := MulAction.toPermHom H (H ⧸ P₂)
  change ψ.ker ≤ P₂ at hleP; change Nat.card H ≤ 6 * Nat.card ψ.ker at hge4
  change Nat.card ψ.ker ∣ Nat.card P₂ at hd8; rw [hn] at hge4; rw [hP2] at hd8
  let Oc := MulAction.orbit H (p c)
  let _ : Fintype Oc := Set.Finite.fintype (Set.finite_range fun g : H ↦ g • p c)
  have hOc : Fintype.card Oc = 6 := by
    have hq := (stabilizer H (p c)).index_mul_card
    rw [Subgroup.index, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (p c)),
      Nat.card_eq_fintype_card, hn, hrc] at hq
    exact Nat.eq_div_of_mul_eq_left (by decide) hq
  have hanti (q : S2) : (Finset.univ.filter fun x : Oc ↦ x.val = q ∨ x.val = anti q).card ≤ 2 := by
    have h1 (t : S2) : (Finset.univ.filter fun x : Oc ↦ x.val = t).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ hx _ hy ↦
        Subtype.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    rw [Finset.filter_or]; exact (Finset.card_union_le _ _).trans (by linarith [h1 q, h1 (anti q)])
  have hker4 : Nat.card ψ.ker = 4 := by
    rcases hd8 with ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> try omega
    exfalso; have hk8 : Nat.card ψ.ker = 8 := by omega
    have _ : P₂.Normal :=
      (Subgroup.eq_of_le_of_card_ge hleP (by omega)).symm ▸ MonoidHom.normal_ker ψ
    obtain ⟨q₂, hq1, hq2⟩ : ∃ q₂ : Oc, q₂.val ≠ p c ∧ q₂.val ≠ anti (p c) := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset Oc) ⊆
          Finset.univ.filter fun x : Oc ↦ x.val = p c ∨ x.val = anti (p c) := fun x _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          if h1 : x.val = p c then .inl h1 else .inr (hall x h1)⟩
      have := (Finset.card_le_card hsub).trans (hanti (p c))
      rw [Finset.card_univ, hOc] at this; omega
    let A := stabilizer H (p c); let B := stabilizer H q₂.val
    have hB : Nat.card B = 4 := by
      rcases q₂.property with ⟨g, hg⟩; change g • p c = q₂.val at hg
      rw [show B = stabilizer H (g • p c) by rw [hg], card_stab_smul, hrc]
    have hQP (Q : Sylow 2 H) : (Q : Subgroup H) ≤ P₂ := by
      have hleQ := (IsPGroup.of_card (p := 2) (n := 3) hP2).le_sylow_of_normal Q
      have hQ8 := card_sylow_of_dvd (k := 3) (m := 3) (by decide) (hn.trans (by decide)) Q
      exact (Subgroup.eq_of_le_of_card_ge hleQ (by rw [hQ8, hP2]; norm_num)).symm.le
    obtain ⟨QA, hQA⟩ := (IsPGroup.of_card (p := 2) (n := 2) hrc).exists_le_sylow
    obtain ⟨QB, hQB⟩ := (IsPGroup.of_card (p := 2) (n := 2) hB).exists_le_sylow
    have hdisj {h : H} (hA : h ∈ A) (hB' : h ∈ B) : h = 1 := by
      by_contra hh; obtain ⟨N, hN⟩ := fixed_poles_of_mem_map hh
      rcases (hN (p c)).mp hA with rfl | hpc <;> rcases (hN q₂.val).mp hB' with hq | hq
      exacts [hq1 hq, hq2 hq, hq2 (by rw [hq, hpc]; exact (unitSphereAntipode_involutive N).symm),
        hq1 (hq.trans hpc.symm)]
    let pm : A × B → P₂ := fun x ↦
      ⟨x.1.val * x.2.val,
        mul_mem ((hQA.trans (hQP QA)) x.1.property) ((hQB.trans (hQP QB)) x.2.property)⟩
    have hinj : Function.Injective pm := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
      have heq' : a₁.val * b₁.val = a₂.val * b₂.val := congrArg Subtype.val heq
      have hm : a₂.val⁻¹ * a₁.val = b₂.val * b₁.val⁻¹ := by
        rw [show a₂.val⁻¹ * a₁.val = a₂.val⁻¹ * (a₁.val * b₁.val) * b₁.val⁻¹ by group, heq']; group
      have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp
        (hdisj (mul_mem (inv_mem a₂.property) a₁.property)
          (hm ▸ mul_mem b₂.property (inv_mem b₁.property)))).symm
      subst ha; simp only [inv_mul_cancel] at hm
      exact Prod.ext rfl (Subtype.ext (mul_inv_eq_one.mp hm.symm).symm)
    have hle := Nat.card_le_card_of_injective pm hinj
    rw [Nat.card_prod, hrc, hB, hP2] at hle; omega
  have hksq (x : H) (hx : x ∈ ψ.ker) : x ^ 2 = 1 := by
    by_contra hnsq
    have hx4 : orderOf (⟨x, hx⟩ : ψ.ker) = 4 := by
      have hd := hker4 ▸ orderOf_dvd_natCard (⟨x, hx⟩ : ψ.ker)
      have := orderOf_pos (⟨x, hx⟩ : ψ.ker)
      have h2 : orderOf (⟨x, hx⟩ : ψ.ker) ≠ 2 :=
        fun e ↦ hnsq (congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp (by rw [e])))
      have h1 : orderOf (⟨x, hx⟩ : ψ.ker) ≠ 1 := fun e ↦
        hnsq (by rw [show x = 1 from congrArg Subtype.val (orderOf_eq_one_iff.mp e), one_pow])
      have := Nat.le_of_dvd (by decide) hd; interval_cases orderOf (⟨x, hx⟩ : ψ.ker) <;> omega
    have hx4H : orderOf x = 4 := by simpa only [Subgroup.orderOf_mk] using hx4
    have hx1 : x ≠ 1 := fun h1 ↦ hnsq (by rw [h1, one_pow])
    obtain ⟨N, hN⟩ := fixed_poles_of_mem_map hx1
    have hfix : (x • N : S2) = N := (hN N).mpr (.inl rfl)
    obtain ⟨i, g₀, hg₀⟩ := horb N ⟨x, hx1, hfix⟩
    have hge4 : 4 ≤ Nat.card (stabilizer H (p i)) := by
      have hle : Subgroup.zpowers x ≤ stabilizer H N := Subgroup.zpowers_le.mpr hfix
      have := Subgroup.card_le_of_le hle
      rwa [Nat.card_zpowers, hx4H, ← hg₀, card_stab_smul] at this
    have hic : i = c := eq_of_fin3_ne hac.symm hbc.symm hab
      (f := fun k ↦ Nat.card (stabilizer H (p k))) (by intro h; rw [h, hra] at hge4; omega)
      (by intro h; rw [h, hrb] at hge4; omega)
    have hNO : N ∈ Oc := ⟨g₀, hic ▸ hg₀⟩
    have hzp : Subgroup.zpowers (⟨x, hx⟩ : ψ.ker) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx4, hker4])
    have hpres (g : H) : g • N = N ∨ g • N = anti N := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_top
        (⟨g⁻¹ * x * g, (MonoidHom.normal_ker ψ).conj_mem x hx g⁻¹⟩ : ψ.ker))
      have hxk : ((x ^ k : H) • N : S2) = N := Subgroup.zpow_mem (stabilizer H N) hfix k
      have hxkeq : x ^ k = g⁻¹ * x * g := by simpa using congrArg Subtype.val hk
      refine (hN (g • N)).mp ?_
      rw [← mul_smul, show x * g = g * (g⁻¹ * x * g) by group, mul_smul, ← hxkeq, hxk]
    have hsub : (Finset.univ : Finset Oc) ⊆
        Finset.univ.filter fun z : Oc ↦ z.val = N ∨ z.val = anti N := fun z _ ↦ by
      rcases z.property with ⟨g, hg⟩; rcases hNO with ⟨g₁, hg₁⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show z.val = (g * g₁⁻¹) • N by
        change g • p c = z.val at hg; change g₁ • p c = N at hg₁
        rw [mul_smul, ← hg₁, inv_smul_smul, hg]) ▸ hpres (g * g₁⁻¹)⟩
    have := (Finset.card_le_card hsub).trans (hanti N); rw [Finset.card_univ, hOc] at this; omega
  obtain ⟨u, _, hleO⟩ :=
    exists_conj_le_binaryOctahedral_of_normal_kleinFour Γ hm1 ψ.ker hker4 hksq
  have _ := finite_map (MulAut.conj u).toMonoidHom Γ
  exact ⟨u, Subgroup.eq_of_le_of_card_ge hleO
    (by rw [card_map_conj Γ u, hΓ, natCard_binaryOctahedralSubgroup])⟩

private def reChoiceCode : Fin 5 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (8, 0) | 3 => (3, -1) | 4 => (3, 1)

private noncomputable def reChoiceVal (i : Fin 5) : ℝ :=
  (((reChoiceCode i).1 : ℝ) + ((reChoiceCode i).2 : ℝ) * Real.sqrt 5) / 8

private lemma re_sq_of_mem_cyclic_ten {u : UQ}
    (hm : ∃ n ∈ ({1, 2, 3, 5} : Set ℕ), ∃ v : UQ,
      u ∈ (cyclicUnitarySubgroup (2 * n)).comap (MulAut.conj v).toMonoidHom) :
    ∃ idx : Fin 5, (u : ℍ[ℝ]).re ^ 2 = reChoiceVal idx := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); obtain ⟨d, hd, v, hv⟩ := hm
  have hd_pos : 0 < 2 * d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    cyclicUnitarySubgroup_def] at hv
  obtain ⟨m, _, hpow⟩ :=
    exists_pow_lt_zpowers (by rw [orderOf_cyclicUnitaryGenerator hd_pos]; exact hd_pos) hv
  have hd0 : (d : ℝ) ≠ 0 := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hcos_npi (x : ℝ) (q : ℕ) : Real.cos (x + (q : ℝ) * Real.pi) ^ 2 = Real.cos x ^ 2 := by
    rw [Real.cos_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm q 2, pow_mul]; simp
  change cyclicUnitaryGenerator (2 * d) ^ m = v * u * v⁻¹ at hpow
  rw [← re_conj_unitary v u, ← hpow, re_cyclicUnitaryGenerator_pow,
    show (m : ℝ) * (2 * Real.pi / ((2 * d : ℕ) : ℝ)) =
      ((m % d : ℕ) : ℝ) * (Real.pi / d) + ((m / d : ℕ) : ℝ) * Real.pi by
        have : (m : ℝ) = d * (m / d : ℕ) + (m % d : ℕ) := by
          exact_mod_cast (Nat.div_add_mod m d).symm
        rw [this]; push_cast; field_simp [hd0]; ring, hcos_npi]
  have hc0 : Real.cos (((0 : ℕ) : ℝ) * (Real.pi / d)) ^ 2 = reChoiceVal 2 := by
    simp [reChoiceVal, reChoiceCode]
  have hsub (x : ℝ) : Real.cos (Real.pi - x) ^ 2 = Real.cos x ^ 2 := by rw [Real.cos_pi_sub, neg_sq]
  have h1 : Real.cos (Real.pi / 3) ^ 2 = reChoiceVal 1 := by
    simp [reChoiceVal, reChoiceCode]; norm_num
  have h3 : Real.cos (2 * Real.pi / 5) ^ 2 = reChoiceVal 3 := by
    rw [cos_two_pi_div_five]; simp only [reChoiceVal, reChoiceCode]; push_cast; nlinarith [hsq5]
  have h4 : Real.cos (Real.pi / 5) ^ 2 = reChoiceVal 4 := by
    rw [Real.cos_pi_div_five]; simp only [reChoiceVal, reChoiceCode]; push_cast; nlinarith [hsq5]
  have hc (a b : ℕ) (θ : ℝ) (h : ((a : ℝ) / b) * Real.pi = θ) :
      Real.cos ((a : ℝ) * (Real.pi / (b : ℕ))) ^ 2 = Real.cos θ ^ 2 := by rw [← h]; congr 2; ring
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨2, by simpa [show m % 1 = 0 by omega] using hc0⟩
  · have : m % 2 < 2 := Nat.mod_lt m (by decide); interval_cases m % 2
    exacts [⟨2, hc0⟩, ⟨0, by simp [reChoiceVal, reChoiceCode]⟩]
  · have : m % 3 < 3 := Nat.mod_lt m (by decide); interval_cases m % 3
    exacts [⟨2, hc0⟩, ⟨1, by rw [hc 1 3 (Real.pi / 3) (by push_cast; ring), h1]⟩,
      ⟨1, by rw [hc 2 3 (Real.pi - Real.pi / 3) (by push_cast; ring), hsub, h1]⟩]
  · have : m % 5 < 5 := Nat.mod_lt m (by decide); interval_cases m % 5
    exacts [⟨2, hc0⟩, ⟨4, by rw [hc 1 5 (Real.pi / 5) (by push_cast; ring), h4]⟩,
      ⟨3, by rw [hc 2 5 (2 * Real.pi / 5) (by push_cast; ring), h3]⟩,
      ⟨3, by rw [hc 3 5 (Real.pi - 2 * Real.pi / 5) (by push_cast; ring), hsub, h3]⟩,
      ⟨4, by rw [hc 4 5 (Real.pi - Real.pi / 5) (by push_cast; ring), hsub, h4]⟩]

private lemma exists_octahedral_conj_eq_icosahedralGen {g : UQ}
    (hre : (g : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4)
    (hi : ∃ i : Fin 5, (g : ℍ[ℝ]).imI ^ 2 = reChoiceVal i)
    (hj : ∃ i : Fin 5, (g : ℍ[ℝ]).imJ ^ 2 = reChoiceVal i)
    (hk : ∃ i : Fin 5, (g : ℍ[ℝ]).imK ^ 2 = reChoiceVal i) :
    ∃ w ∈ Ost, w * g * w⁻¹ = icoG := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hirr : Irrational (Real.sqrt 5) := by simpa using (by decide : Nat.Prime 5).irrational_sqrt
  obtain ⟨c1, hc1⟩ := hi; obtain ⟨c2, hc2⟩ := hj; obtain ⟨c3, hc3⟩ := hk
  have hsum : reChoiceVal c1 + reChoiceVal c2 + reChoiceVal c3 = (5 + Real.sqrt 5) / 8 := by
    have hns := unitary_normSq g; rw [normSq_def', hre] at hns
    rw [← hc1, ← hc2, ← hc3]; nlinarith [hsq5]
  set A : ℤ := (reChoiceCode c1).1 + (reChoiceCode c2).1 + (reChoiceCode c3).1 - 5
  set B : ℤ := (reChoiceCode c1).2 + (reChoiceCode c2).2 + (reChoiceCode c3).2 - 1
  have hlin : (A : ℝ) + (B : ℝ) * Real.sqrt 5 = 0 := by
    simp only [A, B, reChoiceVal] at hsum ⊢; push_cast; linarith
  have hb0 : B = 0 := by_contra fun hne ↦ hirr ⟨(-A : ℚ) / (B : ℚ), by
    have hB : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne; push_cast; rw [div_eq_iff hB]; linarith⟩
  have ha0 : A = 0 := Int.cast_eq_zero (α := ℝ) |>.mp
    (by rw [hb0, Int.cast_zero, zero_mul] at hlin; linarith)
  have hperm := (by decide : ∀ x y z : Fin 5,
    (reChoiceCode x).1 + (reChoiceCode y).1 + (reChoiceCode z).1 - 5 = 0 →
    (reChoiceCode x).2 + (reChoiceCode y).2 + (reChoiceCode z).2 - 1 = 0 →
    (x = 4 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 4 ∧ z = 0) ∨ (x = 4 ∧ y = 0 ∧ z = 1) ∨
    (x = 0 ∧ y = 4 ∧ z = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 4) ∨ (x = 0 ∧ y = 1 ∧ z = 4)) c1 c2 c3 ha0 hb0
  have hQ_O := binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup.trans
    binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
  let wCyc : UQ := ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    (mem_unitary_iff_normSq_eq_one _).mpr (by simp only [normSq_def']; norm_num)⟩
  have hwCyc_O : wCyc ∈ Ost := by
    change wCyc ∈ binaryOctahedralSubgroup; rw [← normalizer_binaryDihedralUnitarySubgroup_two]
    have hmk {x y : UQ} (hx : (x : ℍ[ℝ]) = y) (hy : y ∈ Q8) := Subtype.ext hx ▸ hy
    refine conj_Q8_mem_normalizer (hmk ?_ (unitJ_mem_binaryDihedralUnitarySubgroup 2))
      (hmk ?_ unitK_mem_Q8) <;>
      · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [wCyc]; norm_num
  have hconj_oct (u : UQ) :
      ((octG * u * octG⁻¹ : UQ) : ℍ[ℝ]).imI ^ 2 = (u : ℍ[ℝ]).imI ^ 2 ∧
      ((octG * u * octG⁻¹ : UQ) : ℍ[ℝ]).imJ ^ 2 = (u : ℍ[ℝ]).imK ^ 2 ∧
      ((octG * u * octG⁻¹ : UQ) : ℍ[ℝ]).imK ^ 2 = (u : ℍ[ℝ]).imJ ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    rw [unitary_conj_val]
    refine ⟨?_, ?_, ?_⟩ <;> simp [coe_octahedralGen] <;> ring_nf <;> rw [hsq2] <;> ring
  have hconj_cyc (u : UQ) :
      ((wCyc * u * wCyc⁻¹ : UQ) : ℍ[ℝ]).imI = (u : ℍ[ℝ]).imK ∧
      ((wCyc * u * wCyc⁻¹ : UQ) : ℍ[ℝ]).imJ = (u : ℍ[ℝ]).imI ∧
      ((wCyc * u * wCyc⁻¹ : UQ) : ℍ[ℝ]).imK = (u : ℍ[ℝ]).imJ := by
    rw [unitary_conj_val]; refine ⟨?_, ?_, ?_⟩ <;> simp [wCyc] <;> ring
  have hval4 : reChoiceVal 4 = ((Real.sqrt 5 + 1) / 4) ^ 2 := by
    simp only [reChoiceVal, reChoiceCode]; push_cast; nlinarith [hsq5]
  have hval1 : reChoiceVal 1 = (1 / 2 : ℝ) ^ 2 := by simp [reChoiceVal, reChoiceCode]; norm_num
  have hval0 : reChoiceVal 0 = 0 := by simp [reChoiceVal, reChoiceCode]
  have fin (p : UQ) (hp : p ∈ Ost)
      (h1' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imI ^ 2 = reChoiceVal 4)
      (h2' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imJ ^ 2 = reChoiceVal 1)
      (h3' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imK ^ 2 = reChoiceVal 0) :
      ∃ w ∈ Ost, w * g * w⁻¹ = icoG := by
    set u := p * g * p⁻¹
    have hure : (u : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 := by rw [re_conj_unitary, hre]
    have huk : (u : ℍ[ℝ]).imK = 0 := sq_eq_zero_iff.mp (h3'.trans hval0)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1'.trans hval4) with hi1 | hi1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2'.trans hval1) with hj1 | hj1
    exacts [⟨p, hp, by change u = icoG; exact Subtype.ext (by ext <;> simp [hure, hi1, hj1, huk])⟩,
      ⟨unitI * p, mul_mem (hQ_O unitI_mem_Q8) hp, Subtype.ext (by
        rw [show (unitI * p) * g * (unitI * p)⁻¹ = unitI * u * unitI⁻¹ by dsimp [u]; group,
          unitary_conj_val]; ext <;> simp [hure, hi1, hj1, huk])⟩,
      ⟨unitJ * p, mul_mem (hQ_O (unitJ_mem_binaryDihedralUnitarySubgroup 2)) hp, Subtype.ext (by
        rw [show (unitJ * p) * g * (unitJ * p)⁻¹ = unitJ * u * unitJ⁻¹ by dsimp [u]; group,
          unitary_conj_val]; ext <;> simp [hure, hi1, hj1, huk])⟩,
      ⟨unitK * p, mul_mem (hQ_O unitK_mem_Q8) hp, Subtype.ext (by
        rw [show (unitK * p) * g * (unitK * p)⁻¹ = unitK * u * unitK⁻¹ by dsimp [u]; group,
          unitary_conj_val]; ext <;> simp [hure, hi1, hj1, huk])⟩]
  have foct (p : UQ) (hp : p ∈ Ost)
      (h1' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imI ^ 2 = reChoiceVal 4)
      (h2' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imJ ^ 2 = reChoiceVal 0)
      (h3' : ((p * g * p⁻¹ : UQ) : ℍ[ℝ]).imK ^ 2 = reChoiceVal 1) :=
    have ho := hconj_oct (p * g * p⁻¹)
    fin (octG * p) (mul_mem octahedralGen_mem_binaryOctahedralSubgroup hp)
      (by rw [show (octG * p) * g * (octG * p)⁻¹ =
        octG * (p * g * p⁻¹) * octG⁻¹ by group]; exact ho.1.trans h1')
      (by rw [show (octG * p) * g * (octG * p)⁻¹ =
        octG * (p * g * p⁻¹) * octG⁻¹ by group]; exact ho.2.1.trans h3')
      (by rw [show (octG * p) * g * (octG * p)⁻¹ =
        octG * (p * g * p⁻¹) * octG⁻¹ by group]; exact ho.2.2.trans h2')
  have h1 := hconj_cyc g; have h2 := hconj_cyc (wCyc * g * wCyc⁻¹)
  have hW2 := mul_mem hwCyc_O hwCyc_O
  have hsq : (wCyc * wCyc) * g * (wCyc * wCyc)⁻¹ = wCyc * (wCyc * g * wCyc⁻¹) * wCyc⁻¹ := by group
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact fin 1 (one_mem _) (by simp [hc1]) (by simp [hc2]) (by simp [hc3])
  · exact foct (wCyc * wCyc) hW2 (by rw [hsq, h2.1, h1.2.2, hc2])
      (by rw [hsq, h2.2.1, h1.1, hc3]) (by rw [hsq, h2.2.2, h1.2.1, hc1])
  · exact foct 1 (one_mem _) (by simp [hc1]) (by simp [hc2]) (by simp [hc3])
  · exact fin (wCyc * wCyc) hW2 (by rw [hsq, h2.1, h1.2.2, hc2])
      (by rw [hsq, h2.2.1, h1.1, hc3]) (by rw [hsq, h2.2.2, h1.2.1, hc1])
  · exact fin wCyc hwCyc_O (by rw [h1.1, hc3]) (by rw [h1.2.1, hc1]) (by rw [h1.2.2, hc2])
  · exact foct wCyc hwCyc_O (by rw [h1.1, hc3]) (by rw [h1.2.1, hc1]) (by rw [h1.2.2, hc2])

private lemma exists_conj_icosahedral_case (Γ : Subgroup UQ) [Finite Γ] {p : Fin 3 → S2}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : Nat.card (stabilizer (rotH Γ) (p a)) = 2)
    (hrb : Nat.card (stabilizer (rotH Γ) (p b)) = 3)
    (hrc : Nat.card (stabilizer (rotH Γ) (p c)) = 5) (hn : Nat.card (rotH Γ) = 60)
    (horb : ∀ q : S2, (∃ h : rotH Γ, h ≠ 1 ∧ (h • q : S2) = q) →
      ∃ i : Fin 3, ∃ g : rotH Γ, g • p i = q) :
    ∃ u : UQ, conjG Γ u = Ist := by
  classical
  let H := rotH Γ; have _ := finite_map rotSp Γ; let _ := Fintype.ofFinite H
  have hm1 : (-1 : UQ) ∈ Γ := neg_one_mem_of_even_natCard_map_unitSphereRotHom ⟨30, by rw [hn]⟩
  have hΓ_card : Nat.card Γ = 120 := by
    rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1, hn]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord_set (h : H) : orderOf h = 1 ∨ orderOf h = 2 ∨ orderOf h = 3 ∨ orderOf h = 5 := by
    rcases orderOf_stab_cases hab hac hbc horb h with rfl | ⟨_, hd | hd | hd⟩
    · simp
    · have := Nat.le_of_dvd (by decide) (hra ▸ hd); omega
    · have := Nat.le_of_dvd (by decide) (hrb ▸ hd); interval_cases orderOf h <;> omega
    · have := Nat.le_of_dvd (by decide) (hrc ▸ hd); interval_cases orderOf h <;> omega
  have hSylow4 (Q : Sylow 2 H) : Nat.card (Q : Subgroup H) = 4 :=
    card_sylow_of_dvd (k := 2) (m := 15) (by decide) (hn.trans (by decide)) Q
  have hSylow5 (Q : Sylow 5 H) : Nat.card (Q : Subgroup H) = 5 :=
    card_sylow_of_dvd (k := 1) (m := 12) (by decide) (hn.trans (by decide)) Q
  have hSylow_sq (Q : Sylow 2 H) (x : H) (hx : x ∈ (Q : Subgroup H)) : x ^ 2 = 1 := by
    have hd : orderOf x ∣ 4 := (Subgroup.orderOf_mk x hx) ▸ hSylow4 Q ▸ orderOf_dvd_natCard _
    rcases hord_set x with h | h | h | h <;>
      [rw [orderOf_eq_one_iff.mp h, one_pow]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h]);
        (rw [h] at hd; norm_num at hd); (rw [h] at hd; norm_num at hd)]
  have sylow2_le_cent (Q : Sylow 2 H) {h : H} (hh : h ∈ (Q : Subgroup H)) :
      (Q : Subgroup H) ≤ centralizer ({h} : Set H) := fun x hx _ hz ↦
    Set.mem_singleton_iff.mp hz ▸ congrArg Subtype.val
      (comm_of_sq (fun u : Q ↦ Subtype.ext (hSylow_sq Q u.val u.property)) ⟨h, hh⟩ ⟨x, hx⟩)
  have hno_cent {y : H} {p₀ q : ℕ} [Fact (Nat.Prime q)] (hy : orderOf y = p₀)
      (hc : Nat.Coprime p₀ q) (h5 : 5 < p₀ * q) (hq : q ∣ Nat.card (centralizer ({y} : Set H))) :
      False := by
    obtain ⟨x, _⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({y} : Set H)) q hq
    have hxo : orderOf x.val = q := by rwa [← Subgroup.orderOf_mk x.val x.property]
    have hp := Commute.orderOf_mul_eq_mul_orderOf_of_coprime (x.property y rfl) (hy ▸ hxo ▸ hc)
    rcases hord_set (y * x.val) with h | h | h | h <;> rw [h, hy, hxo] at hp <;> omega
  have hC4 {h : H} (hh1 : h ≠ 1) (hh_sq : h ^ 2 = 1) :
      Nat.card (centralizer ({h} : Set H)) = 4 := by
    let C := centralizer ({h} : Set H)
    have hord2 := orderOf_prime_ne1 Nat.prime_two hh1 (orderOf_dvd_of_pow_eq_one hh_sq)
    obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (G := Subgroup.zpowers h) (p := 2) (n := 1)
      (by rw [Nat.card_zpowers, hord2]; norm_num)).exists_le_sylow
    obtain ⟨k, hk⟩ := hSylow4 Q ▸
      Subgroup.card_dvd_of_le (sylow2_le_cent Q (hQ (Subgroup.mem_zpowers h)))
    have hk15 : k ∣ 15 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp
      (by have := Subgroup.card_subgroup_dvd_card C; rwa [hk, hn] at this)
    have hk1 := (by decide : ∀ m ≤ 15, m ∣ 15 → ¬ 3 ∣ m → ¬ 5 ∣ m → m = 1) k
      (Nat.le_of_dvd (by decide) hk15) hk15
      (fun hd ↦ hno_cent hord2 (by decide) (by decide) (hd.trans ⟨4, by rw [hk]; ring⟩))
      (fun hd ↦ hno_cent hord2 (by decide) (by decide) (hd.trans ⟨4, by rw [hk]; ring⟩))
    change Nat.card C = 4 * k at hk; rw [hk, hk1, mul_one]
  have hSylow2_disj {Q₁ Q₂ : Sylow 2 H} {h : H} (hh1 : h ≠ 1) (h1 : h ∈ (Q₁ : Subgroup H))
      (h2 : h ∈ (Q₂ : Subgroup H)) : Q₁ = Q₂ :=
    have hC := hC4 hh1 (hSylow_sq Q₁ h h1)
    Sylow.ext ((Subgroup.eq_of_le_of_card_ge (sylow2_le_cent Q₁ h1) (by rw [hC, hSylow4 Q₁])).trans
      (Subgroup.eq_of_le_of_card_ge (sylow2_le_cent Q₂ h2) (by rw [hC, hSylow4 Q₂])).symm)
  have hSylow5_disj {P₁ P₂ : Sylow 5 H} {h : H} (hh1 : h ≠ 1) (h1 : h ∈ (P₁ : Subgroup H))
      (h2 : h ∈ (P₂ : Subgroup H)) : P₁ = P₂ :=
    have hord5 := orderOf_sub_prime (by decide : Nat.Prime 5) (hSylow5 P₁)
      (fun h0 ↦ hh1 (congrArg Subtype.val h0)) (x := ⟨h, h1⟩)
    Sylow.ext ((Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h1)
      (by rw [Nat.card_zpowers, hord5, hSylow5 P₁])).symm.trans (Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr h2) (by rw [Nat.card_zpowers, hord5, hSylow5 P₂])))
  let _ := Fintype.ofFinite (Sylow 2 H); let _ := Fintype.ofFinite (Sylow 5 H)
  obtain ⟨P₂⟩ := (inferInstance : Nonempty (Sylow 2 H))
  have hS5_ne1 : Fintype.card (Sylow 5 H) ≠ 1 := fun h1 ↦ by
    have _ : Subsingleton (Sylow 5 H) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨P₅⟩ := (inferInstance : Nonempty (Sylow 5 H))
    obtain ⟨y₀, hy₀⟩ := exists_ne1_card (G := P₅) (by rw [hSylow5]; omega)
    set y := y₀.val; have hy_ord := orderOf_sub_prime (by decide : Nat.Prime 5) (hSylow5 P₅) hy₀
    let C := centralizer ({y} : Set H)
    have hC_dvd : Nat.card C ∣ 60 := hn ▸ Subgroup.card_subgroup_dvd_card C
    have hC_le5 : Nat.card C ≤ 5 := (by decide : ∀ k ≤ 60, k ∣ 60 → ¬ 2 ∣ k → ¬ 3 ∣ k → k ≤ 5)
      (Nat.card C) (Nat.le_of_dvd (by decide) hC_dvd) hC_dvd
      (hno_cent hy_ord (by decide) (by decide)) (hno_cent hy_ord (by decide) (by decide))
    let f : H ⧸ C → P₅ := Quotient.lift (fun g : H ↦ ⟨g * y * g⁻¹,
      (Subgroup.mem_normalizer_iff.mp (Sylow.smul_eq_iff_mem_normalizer.mp
        (Subsingleton.elim (g • P₅) P₅)) y).mp y₀.property⟩) fun a b hab ↦ by
      have hc : y * (a⁻¹ * b) = (a⁻¹ * b) * y := (QuotientGroup.leftRel_apply.mp hab) y rfl
      have heq : a * y * a⁻¹ = b * y * b⁻¹ := by
        rw [show a * y * a⁻¹ = b * ((a⁻¹ * b)⁻¹ * (y * (a⁻¹ * b))) * b⁻¹ by group, hc]; group
      exact Subtype.ext heq
    have hinj : Function.Injective f := fun a b hab ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a; obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr fun z hz ↦ ?_)
      have heq : a * y * a⁻¹ = b * y * b⁻¹ := congrArg Subtype.val hab
      rw [Set.mem_singleton_iff.mp hz, show y * (a⁻¹ * b) = a⁻¹ * (a * y * a⁻¹) * b by group, heq]
      group
    have hidx_le5 : Nat.card (H ⧸ C) ≤ 5 := (hSylow5 P₅) ▸ Nat.card_le_card_of_injective f hinj
    have := C.index_mul_card; rw [Subgroup.index, hn] at this; nlinarith
  have hS5_ge6 : 6 ≤ Fintype.card (Sylow 5 H) := by
    have hmod := card_sylow_modEq_one 5 H; rw [Nat.card_eq_fintype_card, Nat.ModEq] at hmod
    have := Fintype.card_pos (α := Sylow 5 H); omega
  have hS2_le5 : Fintype.card (Sylow 2 H) ≤ 5 := by
    let f (q : ℕ) (Q : Sylow q H) := (Finset.univ.filter (· ∈ (Q : Subgroup H))).erase 1
    have hcu {q : ℕ} [Fintype (Sylow q H)] (k : ℕ) (hk : ∀ Q : Sylow q H, Nat.card Q = k)
        (hd : ∀ Q₁ Q₂ : Sylow q H, ∀ h ≠ 1, h ∈ (Q₁ : Subgroup H) → h ∈ (Q₂ : Subgroup H) →
          Q₁ = Q₂) : (Finset.univ.biUnion (f q)).card = (k - 1) * Fintype.card (Sylow q H) := by
      rw [Finset.card_biUnion fun Q₁ _ Q₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne (hd Q₁ Q₂ x (Finset.mem_erase.mp h1).1 (Finset.mem_filter.mp
          (Finset.mem_erase.mp h1).2).2 (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2)]
      trans ∑ _ : Sylow q H, (k - 1)
      · refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩), ← hk Q]
        congr 1; exact (Fintype.card_of_subtype (Finset.univ.filter (· ∈ (Q : Subgroup H)))
          fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))).symm.trans
          Nat.card_eq_fintype_card.symm
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hdisj25 : Disjoint (Finset.univ.biUnion (f 2)) (Finset.univ.biUnion (f 5)) :=
      Finset.disjoint_left.mpr fun x hx₂ hx₅ ↦ by
        obtain ⟨Q₂, _, h2⟩ := Finset.mem_biUnion.mp hx₂
        obtain ⟨Q₅, _, h5⟩ := Finset.mem_biUnion.mp hx₅
        have hord5 := orderOf_sub_prime (by decide : Nat.Prime 5) (hSylow5 Q₅)
          (fun h1 ↦ (Finset.mem_erase.mp h2).1 (congrArg Subtype.val h1))
          (x := ⟨x, (Finset.mem_filter.mp (Finset.mem_erase.mp h5).2).2⟩)
        have := hord5 ▸ orderOf_dvd_of_pow_eq_one
          (hSylow_sq Q₂ x (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2); omega
    have hle60 : (Finset.univ.biUnion (f 2) ∪ Finset.univ.biUnion (f 5)).card ≤ 60 := by
      rw [← hn, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj25, hcu 4 hSylow4 (fun _ _ _ ↦ hSylow2_disj),
      hcu 5 hSylow5 (fun _ _ _ ↦ hSylow5_disj)] at hle60
    have hdvd15 : Fintype.card (Sylow 2 H) ∣ 15 := by
      have := (P₂ : Subgroup H).index_mul_card; rw [hn, hSylow4 P₂] at this
      rw [← (by omega : (P₂ : Subgroup H).index = 15), ← Nat.card_eq_fintype_card]
      exact Sylow.card_dvd_index P₂
    rcases hdvd15 with ⟨t, ht⟩; by_contra! hgt; have ht_lt : t < 3 := by nlinarith
    interval_cases t <;> omega
  let NP := normalizer (P₂ : Set H)
  have hNP_ge12 : 12 ≤ Nat.card NP := by
    have hidx : NP.index ≤ 5 := by
      rw [← Sylow.card_eq_index_normalizer P₂, Nat.card_eq_fintype_card]; exact hS2_le5
    have := NP.index_mul_card; rw [hn] at this; nlinarith
  let ΓN : Subgroup UQ := (NP.map H.subtype).comap rotSp
  obtain ⟨hΓN_le_Γ, hm1_ΓN, hΓN_map, hΓN_card⟩ := lift_unitSphereRotHom_props hm1 NP
  have _ :=
    Finite.of_injective (Subgroup.inclusion hΓN_le_Γ) (Subgroup.inclusion_injective hΓN_le_Γ)
  let P₂_ΓN : Subgroup (rotH ΓN) := (P₂ : Subgroup H).map H.subtype |>.subgroupOf (rotH ΓN)
  have hP₂_ΓN_le : (P₂ : Subgroup H).map H.subtype ≤ rotH ΓN := by
    change _ ≤ ΓN.map rotSp
    rw [show ΓN.map rotSp = NP.map H.subtype from hΓN_map]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have _ : P₂_ΓN.Normal := ⟨fun x ⟨xH, hxH, hxH_eq⟩ g ↦ by
    rcases (hΓN_map ▸ g.property : g.val ∈ NP.map H.subtype) with ⟨gH, hgH, hgH_eq⟩
    exact ⟨gH * xH * gH⁻¹, (Subgroup.mem_normalizer_iff.mp hgH xH).mp hxH, by
      simp only [H] at hxH_eq ⊢; simp only [map_mul, map_inv, hxH_eq, hgH_eq]; rfl⟩⟩
  have hP₂_ΓN_card : Nat.card P₂_ΓN = 4 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (rotH ΓN).subtype_injective).toEquiv,
      Subgroup.map_subgroupOf_eq_of_le hP₂_ΓN_le,
      Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv.symm,
      hSylow4 P₂]
  have hP₂_ΓN_sq (x : rotH ΓN) (hx : x ∈ P₂_ΓN) : x ^ 2 = 1 := by
    rcases hx with ⟨xH, hxH, hxH_eq⟩; apply Subtype.ext; change x.val ^ 2 = 1
    rw [show x.val = H.subtype xH from hxH_eq.symm, ← map_pow, hSylow_sq P₂ xH hxH, map_one]
  obtain ⟨u₁, hQ_M, hM_O⟩ :=
    exists_conj_le_binaryOctahedral_of_normal_kleinFour ΓN hm1_ΓN P₂_ΓN hP₂_ΓN_card hP₂_ΓN_sq
  let M := conjG ΓN u₁; let Γ₁ := conjG Γ u₁
  have _ := finite_map (MulAut.conj u₁).toMonoidHom ΓN
  have _ := finite_map (MulAut.conj u₁).toMonoidHom Γ
  have hΓ₁_card : Nat.card Γ₁ = 120 := hΓ_card ▸ card_map_conj Γ u₁
  have hM_le_Γ₁ : M ≤ Γ₁ := Subgroup.map_mono hΓN_le_Γ
  have hM_eq24 : Nat.card M = 24 := by
    have h24 : 24 ≤ Nat.card M := by
      rw [card_map_conj ΓN u₁]
      change 24 ≤ Nat.card ((NP.map H.subtype).comap rotSp)
      rw [show Nat.card ((NP.map H.subtype).comap rotSp) = 2 * Nat.card NP from hΓN_card]
      dsimp only [H] at hNP_ge12 ⊢; omega
    have h48 := natCard_binaryOctahedralSubgroup ▸ Subgroup.card_dvd_of_le hM_O
    have h120 := hΓ₁_card ▸ Subgroup.card_dvd_of_le hM_le_Γ₁
    have := Nat.le_of_dvd (by omega) h48; interval_cases Nat.card M <;> omega
  have hT_le_Γ₁ : Tst ≤ Γ₁ := by
    dsimp only [Tst]
    rw [← eq_binaryTetrahedralSubgroup_of_card_twentyFour M hQ_M hM_O hM_eq24]
    exact hM_le_Γ₁
  have hm1_Γ₁ : (-1 : UQ) ∈ Γ₁ := hT_le_Γ₁ neg_one_mem_binaryTetrahedralSubgroup
  have hmem_cyclic (u : UQ) (hu : u ∈ Γ₁) : ∃ d ∈ ({1, 2, 3, 5} : Set ℕ), ∃ v : UQ,
      u ∈ (cycU (2 * d)).comap (MulAut.conj v).toMonoidHom := by
    rcases hu with ⟨x, hx, rfl⟩; let xH : H := ⟨rotSp x, x, hx, rfl⟩
    by_cases hxH : xH = 1
    · refine ⟨1, .inl rfl, 1, ?_⟩
      have hc2 : (-1 : UQ) ∈ cycU 2 :=
        (show (-1 : UQ) = cycG 2 by ext <;> simp [Unitary.coe_neg]) ▸ cyclicUnitaryGenerator_mem 2
      rcases mem_ker_unitSphereRotHom.mp (MonoidHom.mem_ker.mpr (congrArg Subtype.val hxH)) with
        rfl | rfl
      · simp
      · simpa [conj_neg_unitary] using hc2
    · obtain ⟨N, hN⟩ := fixed_poles_of_mem_map hxH
      have hfixN : (xH • N : S2) = N := (hN N).mpr (.inl rfl)
      obtain ⟨i, g, hg⟩ := horb N ⟨xH, hxH, hfixN⟩
      let S₀ := ((stabilizer H N).map H.subtype).comap rotSp
      obtain ⟨hS₀_le, _, _, hS₀_card⟩ := lift_unitSphereRotHom_props hm1 (stabilizer H N)
      have _ :=
        Finite.of_injective (Subgroup.inclusion hS₀_le) (Subgroup.inclusion_injective hS₀_le)
      obtain ⟨v₀, hv₀⟩ :=
        exists_conj_cyclicUnitarySubgroup_of_fixed_pole S₀ N fun _ ⟨z, hz, hze⟩ ↦ hze ▸ hz
      rw [hS₀_card, ← hg, card_stab_smul] at hv₀
      have hd_set : Nat.card (stabilizer H (p i)) ∈ ({1, 2, 3, 5} : Set ℕ) := by
        change Nat.card (stabilizer (rotH Γ) (p i)) ∈ _
        rcases fin3_eq hab hac hbc i with rfl | rfl | rfl <;>
          [rw [hra]; rw [hrb]; rw [hrc]] <;> decide
      refine ⟨Nat.card (stabilizer H (p i)), hd_set, v₀ * u₁⁻¹, ?_⟩
      simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      dsimp only [cycU, H] at hv₀ ⊢
      rw [show (v₀ * u₁⁻¹) * (u₁ * x * u₁⁻¹) * (v₀ * u₁⁻¹)⁻¹ = v₀ * x * v₀⁻¹ by group, ← hv₀]
      exact Subgroup.mem_map_of_mem _ ⟨xH, hfixN, rfl⟩
  obtain ⟨g₀, hg₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := Γ₁) 5 (by rw [hΓ₁_card]; decide)
  have hg₀_ord_u : orderOf g₀.val = 5 := by rwa [← Subgroup.orderOf_mk]
  obtain ⟨g, hg_mem, hg_re⟩ : ∃ g ∈ Γ₁, (g : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 := by
    obtain ⟨d, hd_set, v, hv⟩ := hmem_cyclic g₀.val g₀.property
    have hd5 : d = 5 := by
      have hd_pos : 0 < 2 * d := by rcases hd_set with rfl | rfl | rfl | rfl <;> omega
      have hv' : v * g₀.val * v⁻¹ ∈ cycU (2 * d) := by simpa using hv
      have hord_c : orderOf (⟨v * g₀.val * v⁻¹, hv'⟩ : cycU (2 * d)) = 5 := by
        rw [Subgroup.orderOf_mk, show v * g₀.val * v⁻¹ = MulAut.conj v g₀.val by rfl,
          MulEquiv.orderOf_eq, hg₀_ord_u]
      have hle := natCard_cyclicUnitarySubgroup hd_pos ▸ hord_c ▸
        orderOf_dvd_natCard (⟨v * g₀.val * v⁻¹, hv'⟩ : cycU (2 * d))
      rcases hd_set with rfl | rfl | rfl | rfl <;> omega
    subst hd5; have hord10 := orderOf_cyclicUnitaryGenerator (by omega : 0 < 10)
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hv
    change v * g₀.val * v⁻¹ ∈ cycU 10 at hv
    rw [show cycU 10 = Subgroup.zpowers (cycG 10) from cyclicUnitarySubgroup_def 10] at hv
    obtain ⟨m, hm_lt, hpow⟩ := exists_pow_lt_zpowers (by rw [hord10]; decide) hv
    rw [hord10] at hm_lt; change cycG 10 ^ m = v * g₀.val * v⁻¹ at hpow
    have hpow2 (t : ℕ) :
        ((g₀.val ^ t : UQ) : ℍ[ℝ]).re = Real.cos (((t * m : ℕ) : ℝ) * (Real.pi / 5)) := by
      rw [← re_conj_unitary v (g₀.val ^ t),
        show v * g₀.val ^ t * v⁻¹ = (v * g₀.val * v⁻¹) ^ t from conj_pow.symm, ← hpow, ← pow_mul,
        mul_comm m t, re_cyclicUnitaryGenerator_pow]; congr 1; push_cast; ring
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hpow
      have h1 : g₀.val = 1 :=
        (MulAut.conj v).injective (by rw [map_one]; exact hpow.symm)
      rw [h1, orderOf_one] at hg₀_ord_u; omega
    have hm_even : 2 ∣ m := by
      have h10_5m : cycG 10 ^ (5 * m) = 1 := by
        rw [mul_comm, pow_mul, hpow, conj_pow, ← hg₀_ord_u, pow_orderOf_eq_one, mul_one,
          mul_inv_cancel]
      have := hord10 ▸ orderOf_dvd_of_pow_eq_one h10_5m; omega
    rcases hm_even with ⟨t, hm_eq⟩
    have hcos (k : ℕ) (θ : ℝ) (h1 : ((k * m : ℕ) : ℝ) * (Real.pi / 5) = θ)
        (h2 : Real.cos θ = (Real.sqrt 5 - 1) / 4) :
        ∃ g ∈ Γ₁, (g : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 :=
      ⟨g₀.val ^ k, pow_mem g₀.property k, by rw [hpow2 k, h1, h2]⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl
    exacts [hcos 1 (2 * Real.pi / 5) (by rw [hm_eq]; push_cast; ring) cos_two_pi_div_five,
      hcos 3 (2 * Real.pi / 5 + 2 * Real.pi) (by rw [hm_eq]; push_cast; ring)
        (by rw [Real.cos_add_two_pi, cos_two_pi_div_five]),
      hcos 3 ((2 * Real.pi - 2 * Real.pi / 5) + 2 * Real.pi) (by rw [hm_eq]; push_cast; ring)
        (by rw [Real.cos_add_two_pi, Real.cos_two_pi_sub, cos_two_pi_div_five]),
      hcos 1 (2 * Real.pi - 2 * Real.pi / 5) (by rw [hm_eq]; push_cast; ring)
        (by rw [Real.cos_two_pi_sub, cos_two_pi_div_five])]
  have hcoord (q : UQ) (hq : q ∈ Q8) (f : ℍ[ℝ] → ℝ)
      (hre_eq : ((-q * g : UQ) : ℍ[ℝ]).re = f (g : ℍ[ℝ])) :
      ∃ idx : Fin 5, f (g : ℍ[ℝ]) ^ 2 = reChoiceVal idx := by
    have hnq : -q ∈ Γ₁ := (show -q = (-1 : UQ) * q by ext <;> simp [Unitary.coe_neg]) ▸
      mul_mem hm1_Γ₁ (hT_le_Γ₁ (binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup hq))
    obtain ⟨idx, hidx⟩ := re_sq_of_mem_cyclic_ten (hmem_cyclic (-q * g) (mul_mem hnq hg_mem))
    exact ⟨idx, hre_eq ▸ hidx⟩
  obtain ⟨w, hwO, hwg⟩ := exists_octahedral_conj_eq_icosahedralGen hg_re
    (hcoord unitI unitI_mem_Q8 QuaternionAlgebra.imI (by simp [Submonoid.coe_mul, Unitary.coe_neg]))
    (hcoord unitJ (unitJ_mem_binaryDihedralUnitarySubgroup 2) QuaternionAlgebra.imJ
      (by simp [Submonoid.coe_mul, Unitary.coe_neg]))
    (hcoord unitK unitK_mem_Q8 QuaternionAlgebra.imK (by simp [Submonoid.coe_mul, Unitary.coe_neg]))
  let Γ₂ := conjG Γ₁ w
  have hΓ₂_eq : Γ₂ = conjG Γ (w * u₁) := by
    dsimp only [Γ₂, Γ₁, conjG]; rw [Subgroup.map_map]; congr 1; exact MonoidHom.ext fun x ↦ by
      change w * (u₁ * x * u₁⁻¹) * w⁻¹ = (w * u₁) * x * (w * u₁)⁻¹; group
  have hT_le_Γ₂ : Tst ≤ Γ₂ := fun t ht ↦
    ⟨w⁻¹ * t * (w⁻¹)⁻¹, hT_le_Γ₁ (Subgroup.mem_subgroupOf.mp (ker_binaryOctahedralSignHom ▸
      (MonoidHom.normal_ker binaryOctahedralSignHom).conj_mem
        ⟨t, binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup ht⟩
        (ker_binaryOctahedralSignHom.symm ▸ ht) ⟨w⁻¹, inv_mem hwO⟩)),
      by change w * (w⁻¹ * t * (w⁻¹)⁻¹) * w⁻¹ = t; group⟩
  have hico_mem : icoG ∈ Γ₂ := by
    have : w * g * w⁻¹ ∈ Γ₂ := ⟨g, hg_mem, rfl⟩
    rwa [hwg] at this
  have hI_le_Γ₂ : Ist ≤ Γ₂ := fun x hx ↦ by
    obtain ⟨t, ht, k, rfl⟩ := mem_binaryIcosahedralSubgroup_iff.mp hx
    exact mul_mem (hT_le_Γ₂ ht) (pow_mem hico_mem k.val)
  have _ : Finite Γ₂ := hΓ₂_eq ▸ finite_map _ Γ
  exact ⟨w * u₁, (hΓ₂_eq ▸ Subgroup.eq_of_le_of_card_ge hI_le_Γ₂
    (by rw [hΓ₂_eq, card_map_conj Γ (w * u₁), hΓ_card, natCard_binaryIcosahedralSubgroup])).symm⟩

end KleinInternal

/-- **Klein's ADE classification types** for finite subgroups of `unitary ℍ[ℝ]` and `SU(2)`. -/
inductive KleinSubgroupType : Type
  | cyclic (q : ℕ) | binaryDihedral (q : ℕ)
  | binaryTetrahedral | binaryOctahedral | binaryIcosahedral
  deriving DecidableEq, Repr

/-- Validity predicate selecting the canonical irredundant list of Klein subgroup types
(`2 ≤ q` for nontrivial cyclic and binary dihedral families). -/
@[expose] def KleinSubgroupType.Valid : KleinSubgroupType → Prop
  | .cyclic q => 2 ≤ q | .binaryDihedral q => 2 ≤ q | _ => True

@[simp] theorem KleinSubgroupType.valid_cyclic (q : ℕ) :
    KleinSubgroupType.Valid (.cyclic q) ↔ 2 ≤ q := Iff.rfl

@[simp] theorem KleinSubgroupType.valid_binaryDihedral (q : ℕ) :
    KleinSubgroupType.Valid (.binaryDihedral q) ↔ 2 ≤ q := Iff.rfl

@[simp] theorem KleinSubgroupType.valid_binaryTetrahedral :
    KleinSubgroupType.Valid .binaryTetrahedral := trivial

@[simp] theorem KleinSubgroupType.valid_binaryOctahedral :
    KleinSubgroupType.Valid .binaryOctahedral := trivial

@[simp] theorem KleinSubgroupType.valid_binaryIcosahedral :
    KleinSubgroupType.Valid .binaryIcosahedral := trivial

/-- Canonical subgroup of `unitary ℍ[ℝ]` associated to a `KleinSubgroupType`. -/
@[expose] noncomputable def KleinSubgroupType.toUnitarySubgroup :
    KleinSubgroupType → Subgroup (unitary ℍ[ℝ])
  | .cyclic q => cyclicUnitarySubgroup q
  | .binaryDihedral q => if h : q = 0 then ⊥ else @binaryDihedralUnitarySubgroup q ⟨h⟩
  | .binaryTetrahedral => binaryTetrahedralSubgroup
  | .binaryOctahedral => binaryOctahedralSubgroup
  | .binaryIcosahedral => binaryIcosahedralSubgroup

@[simp] theorem KleinSubgroupType.toUnitarySubgroup_cyclic (q : ℕ) :
    KleinSubgroupType.toUnitarySubgroup (.cyclic q) = cyclicUnitarySubgroup q := rfl

@[simp] theorem KleinSubgroupType.toUnitarySubgroup_binaryTetrahedral :
    KleinSubgroupType.toUnitarySubgroup .binaryTetrahedral = binaryTetrahedralSubgroup := rfl

@[simp] theorem KleinSubgroupType.toUnitarySubgroup_binaryOctahedral :
    KleinSubgroupType.toUnitarySubgroup .binaryOctahedral = binaryOctahedralSubgroup := rfl

@[simp] theorem KleinSubgroupType.toUnitarySubgroup_binaryIcosahedral :
    KleinSubgroupType.toUnitarySubgroup .binaryIcosahedral = binaryIcosahedralSubgroup := rfl

/-- Canonical subgroup of `Matrix.specialUnitaryGroup (Fin 2) ℂ` associated to a
`KleinSubgroupType`. -/
@[expose] noncomputable def KleinSubgroupType.toSpecialUnitarySubgroup (t : KleinSubgroupType) :
    Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  t.toUnitarySubgroup.map unitaryEquivSpecialUnitaryGroup.toMonoidHom

theorem KleinSubgroupType.toSpecialUnitarySubgroup_def (t : KleinSubgroupType) :
    t.toSpecialUnitarySubgroup =
      t.toUnitarySubgroup.map unitaryEquivSpecialUnitaryGroup.toMonoidHom := rfl

/-- **Klein's classification of finite subgroups of `unitary ℍ[ℝ]`**: every finite subgroup
`Γ : Subgroup (unitary ℍ[ℝ])` is either trivial or conjugate in `unitary ℍ[ℝ]` to one of
`cyclicUnitarySubgroup q` (`2 ≤ q`), `binaryDihedralUnitarySubgroup q` (`2 ≤ q`),
`binaryTetrahedralSubgroup`, `binaryOctahedralSubgroup`, or `binaryIcosahedralSubgroup`. -/
theorem eq_bot_or_exists_conj_finiteSubgroup_unitary
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    Γ = ⊥ ∨ ∃ u : unitary ℍ[ℝ],
      (∃ q : ℕ, 2 ≤ q ∧ Γ.map (MulAut.conj u).toMonoidHom = cyclicUnitarySubgroup q) ∨
      (∃ (q : ℕ) (_ : NeZero q), 2 ≤ q ∧
        Γ.map (MulAut.conj u).toMonoidHom = binaryDihedralUnitarySubgroup q) ∨
      Γ.map (MulAut.conj u).toMonoidHom = binaryTetrahedralSubgroup ∨
      Γ.map (MulAut.conj u).toMonoidHom = binaryOctahedralSubgroup ∨
      Γ.map (MulAut.conj u).toMonoidHom = binaryIcosahedralSubgroup := by
  classical
  let H := rotH Γ; have _ := finite_map rotSp Γ; have _ : 0 < Nat.card H := Nat.card_pos
  by_cases hH1 : Nat.card H = 1
  · have hle : Γ ≤ rotSp.ker := fun g hg ↦ MonoidHom.mem_ker.mpr
      (by rw [← Subgroup.mem_bot, ← Subgroup.eq_bot_of_card_eq H hH1]; exact ⟨g, hg, rfl⟩)
    by_cases hm1 : (-1 : UQ) ∈ Γ
    · refine .inr ⟨1, .inl ⟨2, le_rfl, ?_⟩⟩
      rw [show (MulAut.conj (1 : UQ)).toMonoidHom = MonoidHom.id _ by ext x <;> simp,
        Subgroup.map_id]
      have hc2 : (2 : ℕ) = Nat.card Γ := by
        rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1]; change 2 = 2 * Nat.card H; omega
      rw [hc2]
      exact eq_cyclicUnitarySubgroup_of_imJ_eq_zero_of_imK_eq_zero Γ fun g hg ↦ by
        rcases mem_ker_unitSphereRotHom.mp (hle hg) with rfl | rfl <;> simp [Unitary.coe_neg]
    · exact .inl (eq_bot_iff.mpr fun g hg ↦
        (mem_ker_unitSphereRotHom.mp (hle hg)).resolve_right fun hm ↦ hm1 (hm ▸ hg))
  · obtain ⟨s, p, hr2, hdvd, hdioph, horb⟩ := pole_orbit_diophantine Γ
    rcases kleins_diophantine_equation (by omega : 2 ≤ Nat.card H) hr2 hdvd hdioph with
      ⟨rfl, hfix⟩ | ⟨rfl, a, b, c, hab, hac, hbc, hc⟩
    · have htop : stabilizer H (p 0) = ⊤ := Subgroup.eq_top_of_card_eq _ (hfix 0)
      obtain ⟨u, hu⟩ := exists_conj_cyclicUnitarySubgroup_of_fixed_pole Γ (p 0) fun g hg ↦
        (htop ▸ Subgroup.mem_top _ : (⟨rotSp g, g, hg, rfl⟩ : H) ∈ _)
      have hle := Nat.card_le_card_of_surjective _ (rotSp.subgroupMap_surjective Γ)
      exact .inr ⟨u, .inl ⟨Nat.card Γ, by change Nat.card H ≤ Nat.card Γ at hle; omega, hu⟩⟩
    · rcases hc with ⟨hra, hrb, hrc, hn⟩ | ⟨hra, hrb, hrc, hn⟩ |
        ⟨hra, hrb, hrc, hn⟩ | ⟨hra, hrb, hrc, hn⟩
      · obtain ⟨q, hq0, u, hq2, hu⟩ :=
          exists_conj_dihedral_case Γ hab hac hbc hra hrb hrc hn horb
        exact .inr ⟨u, .inr (.inl ⟨q, hq0, hq2, hu⟩)⟩
      · obtain ⟨u, hu⟩ := exists_conj_tetrahedral_case Γ hab hac hbc hra hrb hrc hn horb
        exact .inr ⟨u, .inr (.inr (.inl hu))⟩
      · obtain ⟨u, hu⟩ := exists_conj_octahedral_case Γ hab hac hbc hra hrb hrc hn horb
        exact .inr ⟨u, .inr (.inr (.inr (.inl hu)))⟩
      · obtain ⟨u, hu⟩ := exists_conj_icosahedral_case Γ hab hac hbc hra hrb hrc hn horb
        exact .inr ⟨u, .inr (.inr (.inr (.inr hu)))⟩

/-- **Klein's classification** in `KleinSubgroupType` normal form for `unitary ℍ[ℝ]`. -/
theorem exists_conj_eq_toUnitarySubgroup (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    Γ = ⊥ ∨ ∃ (t : KleinSubgroupType) (_ : t.Valid) (u : unitary ℍ[ℝ]),
      Γ.map (MulAut.conj u).toMonoidHom = t.toUnitarySubgroup := by
  rcases eq_bot_or_exists_conj_finiteSubgroup_unitary Γ with rfl |
    ⟨u, ⟨q, hq, he⟩ | ⟨q, hq0, hq, he⟩ | he | he | he⟩
  exacts [.inl rfl, .inr ⟨.cyclic q, hq, u, he⟩, .inr ⟨.binaryDihedral q, hq, u,
    by simpa [KleinSubgroupType.toUnitarySubgroup, hq0.ne] using he⟩,
    .inr ⟨.binaryTetrahedral, trivial, u, he⟩, .inr ⟨.binaryOctahedral, trivial, u, he⟩,
    .inr ⟨.binaryIcosahedral, trivial, u, he⟩]

end Quaternion

namespace Matrix

/-- **Klein's classification of finite subgroups of `SU(2)`**
(`Matrix.specialUnitaryGroup (Fin 2) ℂ`): every finite subgroup of `SU(2)` is either trivial or
conjugate in `SU(2)` to the image under `Quaternion.unitaryEquivSpecialUnitaryGroup` of one of the
five Klein families (`cyclicUnitarySubgroup q`, `TauCeti.SU2.binaryDihedralSubgroup q`, `T*`,
`O*`, or `I*`). -/
theorem eq_bot_or_exists_conj_finiteSubgroup_specialUnitaryGroup
    (G : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [Finite G] :
    G = ⊥ ∨ ∃ P : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∃ q : ℕ, 2 ≤ q ∧ G.map (MulAut.conj P).toMonoidHom =
        (Quaternion.cyclicUnitarySubgroup q).map
          Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) ∨
      (∃ (q : ℕ) (_ : NeZero q), 2 ≤ q ∧ G.map (MulAut.conj P).toMonoidHom =
        TauCeti.SU2.binaryDihedralSubgroup q) ∨
      G.map (MulAut.conj P).toMonoidHom =
        Quaternion.binaryTetrahedralSubgroup.map
          Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom ∨
      G.map (MulAut.conj P).toMonoidHom =
        Quaternion.binaryOctahedralSubgroup.map
          Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom ∨
      G.map (MulAut.conj P).toMonoidHom =
        Quaternion.binaryIcosahedralSubgroup.map
          Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup; let Γ := G.comap e.toMonoidHom
  have _ : Finite Γ := Finite.of_injective (fun x : Γ ↦ (⟨e x.val, x.property⟩ : G))
    fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  have hG : G = Γ.map e.toMonoidHom :=
    (Subgroup.map_comap_eq_self fun g _ ↦ ⟨e.symm g, e.apply_symm_apply g⟩).symm
  have hm (u) (K : Subgroup _) (hK : Quaternion.conjG Γ u = K) :
      G.map (MulAut.conj (e u)).toMonoidHom = K.map e.toMonoidHom := by
    rw [hG, Subgroup.map_map, ← hK, Subgroup.map_map]; congr 1; ext x; simp
  rcases Quaternion.eq_bot_or_exists_conj_finiteSubgroup_unitary Γ with hbot |
    ⟨u, ⟨q, hq, he⟩ | ⟨q, hq0, hq, he⟩ | he | he | he⟩
  exacts [.inl (by rw [hG, hbot, Subgroup.map_bot]), .inr ⟨e u, .inl ⟨q, hq, hm u _ he⟩⟩,
    .inr ⟨e u, .inr (.inl ⟨q, hq0, hq, by
      rw [hm u _ he,
        Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup]⟩)⟩,
    .inr ⟨e u, .inr (.inr (.inl (hm u _ he)))⟩,
    .inr ⟨e u, .inr (.inr (.inr (.inl (hm u _ he))))⟩,
    .inr ⟨e u, .inr (.inr (.inr (.inr (hm u _ he))))⟩]

/-- **Klein's classification** in `KleinSubgroupType` normal form for `SU(2)`. -/
theorem exists_conj_eq_toSpecialUnitarySubgroup
    (G : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [Finite G] :
    G = ⊥ ∨ ∃ (t : Quaternion.KleinSubgroupType) (_ : t.Valid)
        (P : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      G.map (MulAut.conj P).toMonoidHom = t.toSpecialUnitarySubgroup := by
  rcases eq_bot_or_exists_conj_finiteSubgroup_specialUnitaryGroup G with rfl |
    ⟨P, ⟨q, hq, he⟩ | ⟨q, hq0, hq, he⟩ | he | he | he⟩
  exacts [.inl rfl, .inr ⟨.cyclic q, hq, P, he⟩, .inr ⟨.binaryDihedral q, hq, P, by
      simp only [Quaternion.KleinSubgroupType.toSpecialUnitarySubgroup,
        Quaternion.KleinSubgroupType.toUnitarySubgroup]
      split_ifs with h
      exacts [absurd h hq0.ne, by
        rw [@Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q ⟨h⟩]
        exact he]⟩,
    .inr ⟨.binaryTetrahedral, trivial, P, he⟩, .inr ⟨.binaryOctahedral, trivial, P, he⟩,
    .inr ⟨.binaryIcosahedral, trivial, P, he⟩]

end Matrix
end
