module

public import PaperLib.KnotTheory.PDCode.Region.Basic

import TauCeti.GroupTheory.Perm.Partition
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Component
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar

/-!
# Low-Crossing Planar Knot Diagrams and Equivalence to the Unknot

Every spherical planar link diagram of one component with at most two crossings (`n ≤ 2`) presents
the unknot. This module establishes the classification for both unoriented planar-diagram codes
(`TauCeti.PDCode`) and oriented planar-diagram codes (`TauCeti.OrientedPDCode`).

At `n = 0` crossings, a one-component diagram has a single crossing-free loop. At `n = 1`, two of
the three perfect matchings on `Fin 4` reduce (directly or after `rotateCrossing`) to `PDCode.kink`
or `PDCode.kink.mirror` (and their four oriented forms via `OrientedPDCode.adjoinKink`), while the
third matching yields two link components. At `n = 2`, spherical planarity forces `faceCount = 4`;
by a parity/partition count on `D.facePerm`, any monogon-free connected diagram with two crossings
would satisfy `facePerm ^ 2 = 1` and hence `componentPerm ^ 2 = 1`, forcing at least two link
components. Thus every `2`-crossing planar knot diagram contains a monogon that cancels by a single
`reidemeisterOne` move to a `1`-crossing planar knot diagram.

We also record the `OrientedPDCode` isotopy `ReidemeisterEquiv (unknot false) (unknot true)` via a
pair of oriented kinks rotated by two quarter-turns on $S^2$.

## Main declarations

* `TauCeti.PDCode.reidemeisterEquiv_unknot_of_zero`,
  `TauCeti.PDCode.reidemeisterEquiv_unknot_of_one`,
  `TauCeti.PDCode.exists_monogon_of_isPlanar_of_two`,
  `TauCeti.PDCode.reidemeisterEquiv_unknot_of_two`,
  `TauCeti.PDCode.reidemeisterEquiv_unknot_of_le_two`: unoriented Reidemeister equivalence to
  `(OrientedPDCode.unknot true).toPDCode` for all `n ≤ 2`.
* `TauCeti.OrientedPDCode.reidemeisterEquiv_unknot_false_true`,
  `TauCeti.OrientedPDCode.reidemeisterEquiv_unknot_iff`,
  `TauCeti.OrientedPDCode.reidemeisterEquiv_unknot_of_le_two`: oriented Reidemeister equivalence
  between the two crossing-free unknots on $S^2$ and to `unknot true` for all `n ≤ 2`.

## References

* Ryohei Miyadera, Hikaru Manabe, Aoi Murakami, Shoma Morimoto, *A Problem of Knot*,
  arXiv:2409.02932 (2024) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm

namespace TauCeti.PDCode

private theorem toPDCode_unknot_eq (o : Bool) :
    (OrientedPDCode.unknot o).toPDCode = (OrientedPDCode.unknot true).toPDCode := by
  apply PDCode.ext
  · exact Equiv.ext fun x ↦ x.elim0
  · apply Subtype.ext; exact Equiv.ext fun x ↦ x.elim0
  · simp [← OrientedPDCode.card_crossinglessComponents]
  · funext i; exact i.elim0

private theorem isConnected_of_componentCount_eq_one {n : ℕ} (D : PDCode n) (hn : n ≠ 0)
    (hc : D.componentCount = 1) :
    D.toPermutationTriple.IsConnected ∧ D.crossinglessComponentCount = 0 := by
  have hcc : D.crossingComponentCount + D.crossinglessComponentCount = 1 := by
    simpa [PDCode.componentCount_eq] using hc
  have hpos : 0 < D.crossingComponentCount := D.crossingComponentCount_pos hn
  have hle := D.card_monodromyOrbit_le_crossingComponentCount
  have h4n : 4 * n ≠ 0 := by omega
  have hne : Nonempty D.toPermutationTriple.MonodromyOrbit :=
    ⟨Quotient.mk _ ⟨0, Nat.pos_of_ne_zero h4n⟩⟩
  have hmpos : 0 < Nat.card D.toPermutationTriple.MonodromyOrbit := Nat.card_pos
  have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨PermutationTriple.isConnected_iff.mpr ⟨h4n, ⟨fun x y ↦ ?_⟩⟩, by omega⟩
  exact Quotient.exact (hsub.elim (Quotient.mk _ y) (Quotient.mk _ x))

/-- Every `0`-crossing unoriented PD-code with `1` component equals `(unknot true).toPDCode` and
is Reidemeister equivalent to it. -/
theorem reidemeisterEquiv_unknot_of_zero (D : PDCode 0) (hc : D.componentCount = 1) :
    ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := by
  have hcc : D.crossinglessComponentCount = 1 := by
    simpa [componentCount_eq, crossingComponentCount_eq_zero] using hc
  have heq : D = (OrientedPDCode.unknot true).toPDCode := by
    apply PDCode.ext
    · exact Equiv.ext fun x ↦ x.elim0
    · apply Subtype.ext; exact Equiv.ext fun x ↦ x.elim0
    · simpa [← OrientedPDCode.card_crossinglessComponents,
        OrientedPDCode.crossinglessComponents_unknot] using hcc
    · funext i; exact i.elim0
  rw [heq]

private theorem crossingSlotEquiv_one_apply (s : Fin 4) :
    crossingSlotEquiv 1 (0, s) = s :=
  Fin.ext (by rw [crossingSlotEquiv_apply_val, Fin.val_zero, mul_zero, add_zero])

private theorem relabel_halfEdge_symm_crossing {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    (D.relabel D.halfEdge.symm (Equiv.refl _)).crossing i s = crossingSlotEquiv n (i, s) := by
  rw [crossing_relabel, Equiv.refl_symm, Equiv.refl_apply, crossing_apply,
    Equiv.symm_apply_apply]

private theorem rotateCrossing_kink_check (D : PDCode 1)
    (hhe : D.halfEdge = 1) (hcc : D.crossinglessComponentCount = 0)
    (hep : D.edgePair.val = Equiv.swap 0 3 * Equiv.swap 1 2) :
    ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := by
  let D₁ := (D.rotateCrossing 0).relabel (D.rotateCrossing 0).halfEdge.symm (Equiv.refl _)
  have h1 : ReidemeisterEquiv D D₁ :=
    (reidemeisterEquiv_rotateCrossing D 0).trans (reidemeisterEquiv_relabel _ _ _)
  have hD₁ep : D₁.edgePair.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by
    apply Equiv.ext; intro x
    have hx (t : Fin 4) : (D.rotateCrossing 0).halfEdge t = t + 1 := by
      nth_rw 1 [← crossingSlotEquiv_one_apply t]
      rw [rotateCrossing_crossing_self, hhe, Perm.coe_one, id_eq, crossingSlotEquiv_one_apply]
    have hsymm (t : Fin 4) : (D.rotateCrossing 0).halfEdge.symm t = t - 1 :=
      (D.rotateCrossing 0).halfEdge.symm_apply_eq.mpr (by rw [hx]; abel)
    rw [relabel_edgePair, PerfectMatching.congr_val_apply, Equiv.symm_symm,
      rotateCrossing_edgePair, hep, hsymm, hx]
    fin_cases x <;> decide
  have hkep : kink.edgePair.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by
    apply Equiv.ext; intro x
    nth_rw 1 [← crossingSlotEquiv_one_apply x]
    rw [kink_edgePair_apply, slotSmoothing_true, crossingSlotEquiv_one_apply]
  have hkink : D₁ = (if D₁.overPair 0 then kink else kink.mirror) := by
    apply PDCode.ext
    · cases D₁.overPair 0 <;> simp [D₁] <;> rfl
    · apply Subtype.ext; rw [hD₁ep]
      cases D₁.overPair 0 <;> simp [hkep]
    · cases D₁.overPair 0 <;> simp [D₁, hcc]
    · funext i; obtain rfl : i = 0 := Fin.ext (by omega)
      cases D₁.overPair 0 <;> simp
  refine h1.trans ?_
  rw [hkink]
  cases D₁.overPair 0
  · exact reidemeisterEquiv_kink_mirror.symm.trans reidemeisterEquiv_kink_unknot
  · exact reidemeisterEquiv_kink_unknot

/-- Every `1`-crossing unoriented PD-code with `1` link component is Reidemeister equivalent to
`(OrientedPDCode.unknot true).toPDCode`. -/
theorem reidemeisterEquiv_unknot_of_one (D : PDCode 1) (hc : D.componentCount = 1) :
    ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := by
  have hcc : D.crossinglessComponentCount = 0 :=
    (isConnected_of_componentCount_eq_one D (by decide) hc).2
  let D₀ := D.relabel D.halfEdge.symm (Equiv.refl _)
  have hrel : ReidemeisterEquiv D D₀ := reidemeisterEquiv_relabel D D.halfEdge.symm (Equiv.refl _)
  have hD₀he : D₀.halfEdge = 1 := relabel_halfEdge_symm_halfEdge D
  have hD₀cc : D₀.crossinglessComponentCount = 0 := by simp [D₀, hcc]
  have hD₀comp : D₀.componentCount = 1 := by simp [D₀, hc]
  have hpm : IsPerfectMatching D₀.edgePair.val := by
    rw [isPerfectMatching_iff]
    exact ⟨D₀.edgePair.apply_apply, D₀.edgePair.apply_ne⟩
  have hkep : kink.edgePair.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by
    apply Equiv.ext; intro x
    nth_rw 1 [← crossingSlotEquiv_one_apply x]
    rw [kink_edgePair_apply, slotSmoothing_true, crossingSlotEquiv_one_apply]
  rcases (isPerfectMatching_fin_four_iff D₀.edgePair.val).mp hpm with h | h | h
  · have hkink : D₀ = if D₀.overPair 0 then kink else kink.mirror := by
      apply PDCode.ext
      · cases D₀.overPair 0 <;> simp [hD₀he]
      · apply Subtype.ext; rw [h]
        cases D₀.overPair 0 <;> simp [hkep]
      · cases D₀.overPair 0 <;> simp [hD₀cc]
      · funext i; obtain rfl : i = 0 := Fin.ext (by omega); cases D₀.overPair 0 <;> simp
    refine hrel.trans ?_
    rw [hkink]
    cases D₀.overPair 0
    · exact reidemeisterEquiv_kink_mirror.symm.trans reidemeisterEquiv_kink_unknot
    · exact reidemeisterEquiv_kink_unknot
  · exfalso
    have hct : D₀.crossingTurn = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      apply Equiv.ext; intro x
      have hc0 := D₀.crossingTurn_crossing 0 x
      rw [hD₀he, Perm.coe_one, id_eq, crossingSlotEquiv_one_apply, crossing_apply, hD₀he,
        Perm.coe_one, id_eq, crossingSlotEquiv_one_apply, oppositeCrossingSlot_apply] at hc0
      rw [hc0]
      fin_cases x <;> decide
    have hcp : D₀.componentPerm = 1 := by
      rw [componentPerm_def, hct, h]
      ext x; fin_cases x <;> decide
    have h2 : D₀.componentCount = 2 := by
      rw [componentCount_eq, crossingComponentCount_def, hcp, orbitCount_one, hD₀cc, Nat.card_fin]
    omega
  · exact hrel.trans (rotateCrossing_kink_check D₀ hD₀he hD₀cc h)

private theorem perm_sq_eq_one_of_fin8_no_fixed {σ : Perm (Fin 8)}
    (hnf : ∀ x : Fin 8, σ x ≠ x) (hoc : orbitCount σ = 4) : ∀ x : Fin 8, σ (σ x) = x := by
  have hcard : σ.partition.parts.card = 4 := by
    simpa [Equiv.Perm.orbitCount_eq_card_parts_partition] using hoc
  have hsum : σ.partition.parts.sum = 8 := by
    simpa [Equiv.Perm.fullCycleType_def] using Equiv.Perm.sum_fullCycleType σ
  have hge2 : ∀ k ∈ σ.partition.parts, 2 ≤ k := by
    intro k hk
    have hpos : 0 < k := by
      rw [← Equiv.Perm.fullCycleType_def] at hk
      exact Equiv.Perm.pos_of_mem_fullCycleType hk
    have hne1 : k ≠ 1 := by
      intro h1; subst h1
      have hcnt : 0 < σ.partition.parts.count 1 := Multiset.count_pos.mpr hk
      rw [Equiv.Perm.count_one_parts_partition] at hcnt
      have hsup : σ.supportFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x ↦ mem_supportFinset_iff.mpr (hnf x)
      rw [hsup, Finset.card_univ, Fintype.card_fin] at hcnt; omega
    omega
  have hall2 : ∀ k ∈ σ.partition.parts, k = 2 := by
    have hparts_sum : ∀ p : Multiset ℕ, (∀ k ∈ p, 2 ≤ k) →
        (p.map (· - 2)).sum + 2 * p.card = p.sum := fun p hp ↦ by
      induction p using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha : 2 ≤ a := hp a (Multiset.mem_cons_self a s)
        have hs : ∀ k ∈ s, 2 ≤ k := fun k hk ↦ hp k (Multiset.mem_cons_of_mem hk)
        have hih := ih hs
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    have hsub : (σ.partition.parts.map (· - 2)).sum = 0 := by
      have h1 := hparts_sum σ.partition.parts hge2
      omega
    intro k hk
    have hk0 : k - 2 = 0 := by
      by_contra hne
      have hpos : 0 < k - 2 := Nat.pos_of_ne_zero hne
      have hmem : k - 2 ∈ σ.partition.parts.map (· - 2) := Multiset.mem_map.mpr ⟨k, hk, rfl⟩
      have hle := Multiset.le_sum_of_mem hmem
      omega
    have hk2 := hge2 k hk
    omega
  have hlcm : orderOf σ = 2 := by
    rw [← Equiv.Perm.lcm_parts_partition]
    have hne : σ.partition.parts ≠ 0 := by
      intro h0; simp [h0] at hcard
    have heq : σ.partition.parts = Multiset.replicate 4 2 := by
      refine Multiset.eq_replicate.mpr ⟨hcard, hall2⟩
    rw [heq]
    decide
  intro x
  have h2 : σ ^ 2 = 1 := by rw [← hlcm, pow_orderOf_eq_one]
  simpa [sq] using DFunLike.congr_fun h2 x

/-- Every planar `2`-crossing PD-code with `1` link component contains a monogon edge joining
consecutive slots of the same crossing. -/
theorem exists_monogon_of_isPlanar_of_two (D : PDCode 2) (hp : D.IsPlanar)
    (hc : D.componentCount = 1) :
    ∃ i : Fin 2, ∃ s : Fin 4, D.edgePair.val (D.crossing i s) = D.crossing i (s + 1) := by
  by_contra hno
  push Not at hno
  obtain ⟨hconn, hcc⟩ := isConnected_of_componentCount_eq_one D (by decide) hc
  have hcross_cc : D.crossingComponentCount = 1 := by
    have := D.componentCount_eq; omega
  have hface : D.faceCount = 4 :=
    (D.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hp
  have hopp : ∀ (i : Fin 2) (s : Fin 4),
      D.edgePair.val (D.crossing i s) ≠ D.crossing i (s + 2) := by
    intro i s heq
    have hfix1 : D.componentPerm (D.crossing i s) = D.crossing i s := by
      rw [componentPerm_apply, heq, crossing_apply, crossingTurn_crossing,
        oppositeCrossingSlot_apply]
      congr 2; abel
    have hfix2 : D.componentPerm (D.crossing i (s + 2)) = D.crossing i (s + 2) := by
      have heq2 : D.edgePair.val (D.crossing i (s + 2)) = D.crossing i s :=
        D.edgePair.apply_eq_of_apply_eq heq
      rw [componentPerm_apply, heq2, crossing_apply, crossingTurn_crossing,
        oppositeCrossingSlot_apply]
    let j : Fin 2 := i + 1
    have hji : j ≠ i := by fin_cases i <;> decide
    have hne12 : D.crossing i s ≠ D.crossing i (s + 2) := by
      intro h; have hs := (D.crossing_eq_crossing_iff.mp h).2
      have : s + 2 ≠ s := by fin_cases s <;> decide
      exact this hs.symm
    have hne1j : D.crossing i s ≠ D.crossing j 0 :=
      fun h ↦ hji (D.crossing_eq_crossing_iff.mp h).1.symm
    have hne2j : D.crossing i (s + 2) ≠ D.crossing j 0 :=
      fun h ↦ hji (D.crossing_eq_crossing_iff.mp h).1.symm
    have hns1 : ¬ D.componentPerm.SameCycle (D.crossing i s) (D.crossing i (s + 2)) :=
      fun h ↦ hne12 (h.eq_of_left hfix1)
    have hns2 : ¬ D.componentPerm.SameCycle (D.crossing i s) (D.crossing j 0) :=
      fun h ↦ hne1j (h.eq_of_left hfix1)
    have hns3 : ¬ D.componentPerm.SameCycle (D.crossing i (s + 2)) (D.crossing j 0) :=
      fun h ↦ hne2j (h.eq_of_left hfix2)
    have horb : orbitCount D.componentPerm = 2 := by
      rw [crossingComponentCount_def] at hcross_cc
      rcases D.even_orbitCount_componentPerm with ⟨m, hm⟩
      omega
    let instF : Fintype (Quotient (SameCycle.setoid D.componentPerm)) := Fintype.ofFinite _
    have hf : @Fintype.card (Quotient (SameCycle.setoid D.componentPerm)) instF = 2 := by
      rw [← @Nat.card_eq_fintype_card _ instF, ← orbitCount_def]; exact horb
    let q₁ : Quotient (SameCycle.setoid D.componentPerm) := Quotient.mk _ (D.crossing i s)
    let q₂ : Quotient (SameCycle.setoid D.componentPerm) := Quotient.mk _ (D.crossing i (s + 2))
    let q₃ : Quotient (SameCycle.setoid D.componentPerm) := Quotient.mk _ (D.crossing j 0)
    have h12 : q₁ ≠ q₂ := fun h ↦ hns1 (Quotient.exact h)
    have h13 : q₁ ≠ q₃ := fun h ↦ hns2 (Quotient.exact h)
    have h23 : q₂ ≠ q₃ := fun h ↦ hns3 (Quotient.exact h)
    have h3le : 3 ≤ @Fintype.card (Quotient (SameCycle.setoid D.componentPerm)) instF := by
      have hinj : Function.Injective ![q₁, q₂, q₃] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      simpa using @Fintype.card_le_of_injective _ _ _ instF ![q₁, q₂, q₃] hinj
    omega
  have hother : ∀ (i : Fin 2) (s : Fin 4),
      ∃ t : Fin 4, D.edgePair.val (D.crossing i s) = D.crossing (i + 1) t := by
    intro i s
    obtain ⟨⟨j, t⟩, hjt⟩ := (crossingSlotEquiv 2).surjective
      (D.halfEdge.symm (D.edgePair.val (D.crossing i s)))
    have hjt' : D.edgePair.val (D.crossing i s) = D.crossing j t := by
      conv_rhs => rw [crossing_apply, hjt, Equiv.apply_symm_apply]
    by_cases hji : j = i
    · subst hji
      have h0 : t ≠ s := fun h ↦ D.edgePair.apply_ne (D.crossing j s) (h ▸ hjt')
      have h1 : t ≠ s + 1 := fun h ↦ hno j s (h ▸ hjt')
      have h2 : t ≠ s + 2 := fun h ↦ hopp j s (h ▸ hjt')
      have h3 : t ≠ s + 3 := fun h ↦ by
        have hback := D.edgePair.apply_eq_of_apply_eq (h ▸ hjt')
        have hrot : s + 3 + 1 = s := by abel
        exact hno j (s + 3) (by simpa [hrot] using hback)
      exfalso
      have : t = s ∨ t = s + 1 ∨ t = s + 2 ∨ t = s + 3 := by
        fin_cases s <;> fin_cases t <;> decide
      tauto
    · have hj : j = i + 1 := by fin_cases i <;> fin_cases j <;> simp_all
      exact ⟨t, hj ▸ hjt'⟩
  have hfnf : ∀ x : Fin 8, D.facePerm x ≠ x := by
    intro x heq
    obtain ⟨⟨i, r⟩, hp'⟩ := (crossingSlotEquiv 2).surjective (D.halfEdge.symm x)
    have hx : D.crossing i r = x := by rw [crossing_apply, hp', Equiv.apply_symm_apply]
    subst hx
    rw [facePerm_apply, crossing_apply, crossingRotation_crossing] at heq
    obtain ⟨t, ht⟩ := hother i (r + 1)
    rw [ht, ← crossing_apply] at heq
    have h1 := (D.crossing_eq_crossing_iff.mp heq).1
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    exact hne h1
  have hfsq : ∀ x : Fin 8, D.facePerm (D.facePerm x) = x := by
    rw [faceCount_def] at hface
    exact perm_sq_eq_one_of_fin8_no_fixed hfnf hface
  have hf_bij : ∃ f : Fin 4 ≃ Fin 4, ∀ s : Fin 4,
      D.edgePair.val (D.crossing 0 s) = D.crossing 1 (f s) := by
    choose f hf using hother 0
    have hinj : Function.Injective f := fun s₁ s₂ h ↦ by
      have heq : D.edgePair.val (D.crossing 0 s₁) = D.edgePair.val (D.crossing 0 s₂) :=
        (hf s₁).trans ((congrArg (D.crossing 1) h).trans (hf s₂).symm)
      have hinj2 := D.edgePair.val.injective heq
      exact (D.crossing_eq_crossing_iff.mp hinj2).2
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hf⟩
  rcases hf_bij with ⟨f, hf⟩
  have hf_step : ∀ s : Fin 4, f (s + 1) + 1 = f s := by
    intro s
    have hsq := hfsq (D.crossing 0 s)
    have h1 : D.facePerm (D.crossing 0 s) = D.crossing 1 (f (s + 1)) := by
      rw [facePerm_apply, crossing_apply, crossingRotation_crossing]
      exact hf (s + 1)
    have h2 : D.facePerm (D.crossing 1 (f (s + 1))) = D.crossing 0 s := h1 ▸ hsq
    rw [facePerm_apply, crossing_apply, crossingRotation_crossing] at h2
    have h3 : D.edgePair.val (D.crossing 0 s) = D.crossing 1 (f (s + 1) + 1) :=
      D.edgePair.apply_eq_of_apply_eq h2
    exact (D.crossing_eq_crossing_iff.mp (h3.symm.trans (hf s))).2
  have hf_add2 : ∀ s : Fin 4, f (s + 2) = f s + 2 := fun s ↦ by
    have h1 := hf_step s
    have h2 := hf_step (s + 1)
    have hr1 : f (s + 1) = f s - 1 := eq_sub_of_add_eq h1
    have hr2 : f (s + 1 + 1) = f (s + 1) - 1 := eq_sub_of_add_eq h2
    rw [show s + 2 = s + 1 + 1 by abel, hr2, hr1]
    abel
  have hcsq : ∀ x : Fin 8, D.componentPerm (D.componentPerm x) = x := by
    intro x
    obtain ⟨⟨i, s⟩, hp'⟩ := (crossingSlotEquiv 2).surjective (D.halfEdge.symm x)
    have hx : D.crossing i s = x := by rw [crossing_apply, hp', Equiv.apply_symm_apply]
    subst hx
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · have hcp1 : D.componentPerm (D.crossing 0 s) = D.crossing 1 (f s + 2) := by
        rw [componentPerm_apply, hf s, crossing_apply, crossingTurn_crossing,
          oppositeCrossingSlot_apply]
      rw [hcp1, componentPerm_apply]
      have hback : D.edgePair.val (D.crossing 1 (f s + 2)) = D.crossing 0 (s + 2) :=
        D.edgePair.apply_eq_of_apply_eq ((hf (s + 2)).trans (by rw [hf_add2 s]))
      rw [hback, crossing_apply, crossingTurn_crossing, oppositeCrossingSlot_apply]
      congr 2; abel
    · obtain ⟨s', rfl⟩ : ∃ s', f s' = s := f.surjective s
      have hback : D.edgePair.val (D.crossing 1 (f s')) = D.crossing 0 s' :=
        D.edgePair.apply_eq_of_apply_eq (hf s')
      have hcp1 : D.componentPerm (D.crossing 1 (f s')) = D.crossing 0 (s' + 2) := by
        rw [componentPerm_apply, hback, crossing_apply, crossingTurn_crossing,
          oppositeCrossingSlot_apply]
      rw [hcp1, componentPerm_apply, hf (s' + 2), hf_add2 s', crossing_apply,
        crossingTurn_crossing, oppositeCrossingSlot_apply]
      congr 2; abel
  have horb_le : 4 ≤ orbitCount D.componentPerm := by
    have hle := Equiv.Perm.card_le_orderOf_mul_orbitCount D.componentPerm
    have hsq : D.componentPerm ^ 2 = 1 := Equiv.ext fun x ↦ by simpa [sq] using hcsq x
    have hord : orderOf D.componentPerm ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hsq
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    nlinarith
  rw [crossingComponentCount_def] at hcross_cc
  rcases D.even_orbitCount_componentPerm with ⟨m, hm⟩
  omega

private theorem reidemeisterEquiv_rotate_k {n : ℕ} (D : PDCode n) (i : Fin n) :
    ∀ k : ℕ, ReidemeisterEquiv D (Nat.iterate (fun E ↦ E.rotateCrossing i) k D)
  | 0 => .refl D
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (reidemeisterEquiv_rotate_k D i k).trans (reidemeisterEquiv_rotateCrossing _ i)

private theorem rotateCrossing_iterate_crossing {n : ℕ} (D : PDCode n) (i : Fin n) :
    ∀ (k : ℕ) (s : Fin 4),
      (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).crossing i s =
        D.crossing i (s + ⟨k % 4, Nat.mod_lt _ (by decide)⟩)
  | 0, s => by simp
  | k + 1, s => by
    rw [Function.iterate_succ_apply', crossing_apply, rotateCrossing_crossing_self,
      ← crossing_apply, rotateCrossing_iterate_crossing D i k (s + 1)]
    refine congrArg (D.crossing i) (Fin.ext ?_)
    rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_one]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.add_assoc, Nat.add_comm 1 k]

private theorem rotateCrossing_iterate_edgePair {n : ℕ} (D : PDCode n) (i : Fin n) (k : ℕ) :
    (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).edgePair = D.edgePair := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotateCrossing_edgePair, ih]

private theorem rotateCrossing_iterate_crossingless {n : ℕ} (D : PDCode n) (i : Fin n) (k : ℕ) :
    (Nat.iterate (fun E ↦ E.rotateCrossing i) k D).crossinglessComponentCount =
      D.crossinglessComponentCount := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotateCrossing_crossinglessComponentCount, ih]

private theorem exists_monogon_two_three_of_isPlanar_of_two (D : PDCode 2) (hp : D.IsPlanar)
    (hc : D.componentCount = 1) :
    ∃ D' : PDCode 2, ReidemeisterEquiv D D' ∧ D'.halfEdge = 1 ∧
      D'.crossinglessComponentCount = 0 ∧
      D'.edgePair.val (crossingSlotEquiv 2 (1, 2)) = crossingSlotEquiv 2 (1, 3) := by
  obtain ⟨i, s, his⟩ := exists_monogon_of_isPlanar_of_two D hp hc
  let cross₀ : Fin 2 ≃ Fin 2 := if i = 1 then Equiv.refl _ else Equiv.swap 0 1
  let D₁ := D.relabel (Equiv.refl _) cross₀
  have hcross₁ : cross₀.symm 1 = i := by fin_cases i <;> decide
  have h1s : D₁.edgePair.val (D₁.crossing 1 s) = D₁.crossing 1 (s + 1) := by
    rw [crossing_relabel, crossing_relabel, relabel_edgePair, PerfectMatching.congr_val_apply,
      Equiv.refl_symm]
    simp only [Equiv.refl_apply]
    rw [hcross₁, his]
  let k : ℕ := ((s + 2).val) % 4
  let D₂ := Nat.iterate (fun E ↦ E.rotateCrossing 1) k D₁
  have h2_mon : D₂.edgePair.val (D₂.crossing 1 2) = D₂.crossing 1 3 := by
    rw [rotateCrossing_iterate_edgePair, rotateCrossing_iterate_crossing,
      rotateCrossing_iterate_crossing]
    have hk : (⟨k % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s + 2 := by fin_cases s <;> decide
    rw [hk]
    have ha1 : (2 : Fin 4) + (s + 2) = s := by fin_cases s <;> decide
    have ha2 : (3 : Fin 4) + (s + 2) = s + 1 := by fin_cases s <;> decide
    rwa [ha1, ha2]
  let D₃ := D₂.relabel D₂.halfEdge.symm (Equiv.refl _)
  refine ⟨D₃, ?_, relabel_halfEdge_symm_halfEdge D₂, ?_, ?_⟩
  · exact (reidemeisterEquiv_relabel D _ _).trans
      ((reidemeisterEquiv_rotate_k D₁ 1 k).trans (reidemeisterEquiv_relabel D₂ _ _))
  · have hcc : D.crossinglessComponentCount = 0 :=
      (isConnected_of_componentCount_eq_one D (by decide) hc).2
    simp [D₃, D₂, D₁, hcc]
  · have hc2 : D₃.crossing 1 2 = crossingSlotEquiv 2 (1, 2) :=
      relabel_halfEdge_symm_crossing D₂ 1 2
    have hc3 : D₃.crossing 1 3 = crossingSlotEquiv 2 (1, 3) :=
      relabel_halfEdge_symm_crossing D₂ 1 3
    rw [← hc2, ← hc3, crossing_relabel, crossing_relabel, Equiv.refl_symm,
      relabel_edgePair, PerfectMatching.congr_val_apply_apply]
    simp only [Equiv.refl_apply]
    exact congrArg D₂.halfEdge.symm h2_mon

private theorem two_edgePair_one_zero_mem_zero (D : PDCode 2)
    (hc : D.componentCount = 1)
    (h23 : D.edgePair.val (crossingSlotEquiv 2 (1, 2)) = crossingSlotEquiv 2 (1, 3))
    (hhe : D.halfEdge = 1) (t : Fin 4) (ht : t = 0 ∨ t = 1) :
    ∃ s : Fin 4, D.edgePair.val (crossingSlotEquiv 2 (1, t)) = crossingSlotEquiv 2 (0, s) := by
  have hcross_cc : D.crossingComponentCount = 1 := by
    have := (isConnected_of_componentCount_eq_one D (by decide) hc).2
    have := D.componentCount_eq; omega
  obtain ⟨⟨j, s⟩, hjs⟩ := (crossingSlotEquiv 2).surjective
    (D.edgePair.val (crossingSlotEquiv 2 (1, t)))
  by_cases hj0 : j = 0
  · exact ⟨s, hj0 ▸ hjs.symm⟩
  · exfalso
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    have hne_t : s ≠ t := fun h ↦ by
      subst h; exact D.edgePair.apply_ne _ hjs.symm
    have hne_2 : s ≠ 2 := fun h ↦ by
      subst h
      have hback := D.edgePair.apply_eq_of_apply_eq h23
      have heq := D.edgePair.val.injective (hjs.symm.trans hback.symm)
      have := (crossingSlotEquiv 2).injective heq
      rcases ht with rfl | rfl <;> simp at this
    have hne_3 : s ≠ 3 := fun h ↦ by
      subst h
      have heq := D.edgePair.val.injective (hjs.symm.trans h23.symm)
      have := (crossingSlotEquiv 2).injective heq
      rcases ht with rfl | rfl <;> simp at this
    have hst : (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) := by
      rcases ht with rfl | rfl <;> fin_cases s <;> simp_all
    have h01 : D.edgePair.val (crossingSlotEquiv 2 (1, 0)) = crossingSlotEquiv 2 (1, 1) := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hjs.symm
      · exact D.edgePair.apply_eq_of_apply_eq hjs.symm
    have hclosed : ∀ x : Fin 8, ((crossingSlotEquiv 2).symm x).1 = 1 →
        ((crossingSlotEquiv 2).symm (D.componentPerm x)).1 = 1 := by
      intro x hx
      obtain ⟨⟨i, u⟩, rfl⟩ := (crossingSlotEquiv 2).surjective x
      simp only [Equiv.symm_apply_apply] at hx
      subst hx
      have hcr : ∀ k : Fin 4, D.edgePair.val (crossingSlotEquiv 2 (1, k)) =
          crossingSlotEquiv 2 (1, ![1, 0, 3, 2] k) := fun k ↦ by
        fin_cases k
        · exact h01
        · exact D.edgePair.apply_eq_of_apply_eq h01
        · exact h23
        · exact D.edgePair.apply_eq_of_apply_eq h23
      rw [componentPerm_apply, hcr u]
      have hct := D.crossingTurn_crossing 1 (![1, 0, 3, 2] u)
      rw [crossing_apply, hhe, Perm.coe_one, id_eq] at hct
      rw [hct, id_eq, Equiv.symm_apply_apply]
    have hns : ∀ u v : Fin 4,
        ¬ D.componentPerm.SameCycle (crossingSlotEquiv 2 (1, u)) (crossingSlotEquiv 2 (0, v)) := by
      intro u v ⟨k, hk⟩
      have hid : ∀ n : ℤ, ∀ x : Fin 8, ((crossingSlotEquiv 2).symm x).1 = 1 →
          ((crossingSlotEquiv 2).symm ((D.componentPerm ^ n) x)).1 = 1 := by
        have hstep_inv : ∀ x : Fin 8, ((crossingSlotEquiv 2).symm x).1 = 1 →
            ((crossingSlotEquiv 2).symm (D.componentPerm⁻¹ x)).1 = 1 := by
          intro x hx
          by_contra h0
          obtain ⟨⟨i, w⟩, hiw⟩ := (crossingSlotEquiv 2).surjective (D.componentPerm⁻¹ x)
          rw [← hiw, Equiv.symm_apply_apply] at h0
          have hi0 : i = 0 := by fin_cases i <;> simp_all
          subst hi0
          have hfwd : D.componentPerm (crossingSlotEquiv 2 (0, w)) = x := by
            rw [hiw, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          rw [componentPerm_apply] at hfwd
          have hep_in : D.edgePair.val (crossingSlotEquiv 2 (0, w)) =
              D.crossingTurn x := by
            have := congrArg D.crossingTurn hfwd
            rw [D.crossingTurn_apply_apply] at this
            exact this
          have hx1 : ((crossingSlotEquiv 2).symm (D.crossingTurn x)).1 = 1 := by
            obtain ⟨⟨a, b⟩, hab⟩ := (crossingSlotEquiv 2).surjective x
            rw [← hab] at hx; simp only [Equiv.symm_apply_apply] at hx; subst hx
            have ht' := D.crossingTurn_crossing 1 b
            rw [crossing_apply, hhe, Perm.coe_one, id_eq] at ht'
            rw [← hab, ht', id_eq, Equiv.symm_apply_apply]
          obtain ⟨⟨a, b⟩, hab⟩ := (crossingSlotEquiv 2).surjective (D.crossingTurn x)
          rw [← hab] at hx1; simp only [Equiv.symm_apply_apply] at hx1; subst hx1
          rw [← hab] at hep_in
          have h0w : D.edgePair.val (crossingSlotEquiv 2 (0, w)) =
              crossingSlotEquiv 2 (1, b) := hep_in
          have hb_ne : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 := by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
            all_goals subst h
            · have := (D.edgePair.apply_eq_of_apply_eq h0w).symm.trans h01
              have := (crossingSlotEquiv 2).injective this; simp at this
            · have := (D.edgePair.apply_eq_of_apply_eq h0w).symm.trans
                (D.edgePair.apply_eq_of_apply_eq h01)
              have := (crossingSlotEquiv 2).injective this; simp at this
            · have := (D.edgePair.apply_eq_of_apply_eq h0w).symm.trans h23
              have := (crossingSlotEquiv 2).injective this; simp at this
            · have := (D.edgePair.apply_eq_of_apply_eq h0w).symm.trans
                (D.edgePair.apply_eq_of_apply_eq h23)
              have := (crossingSlotEquiv 2).injective this; simp at this
          fin_cases b <;> simp at hb_ne
        intro n
        induction n using Int.induction_on with
        | zero => intro x hx; simpa using hx
        | succ m ih =>
          intro x hx
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
          exact hclosed _ (ih x hx)
        | pred m ih =>
          intro x hx
          rw [sub_eq_add_neg, add_comm (- (m : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          exact hstep_inv _ (ih x hx)
      have h1 := hid k (crossingSlotEquiv 2 (1, u)) (by simp)
      rw [hk, Equiv.symm_apply_apply] at h1
      simp at h1
    have h10 : ¬ D.componentPerm.SameCycle (crossingSlotEquiv 2 (1, 0))
        (crossingSlotEquiv 2 (1, 2)) := by
      have hcyc : D.componentPerm (crossingSlotEquiv 2 (1, 0)) = crossingSlotEquiv 2 (1, 3) := by
        have hct := D.crossingTurn_crossing 1 1
        rw [hhe, Perm.coe_one, id_eq, crossing_apply, hhe, Perm.coe_one, id_eq,
          oppositeCrossingSlot_apply] at hct
        rw [componentPerm_apply, h01, hct]; rfl
      have hcyc2 : D.componentPerm (crossingSlotEquiv 2 (1, 3)) = crossingSlotEquiv 2 (1, 0) := by
        have hct := D.crossingTurn_crossing 1 2
        rw [hhe, Perm.coe_one, id_eq, crossing_apply, hhe, Perm.coe_one, id_eq,
          oppositeCrossingSlot_apply] at hct
        rw [componentPerm_apply, D.edgePair.apply_eq_of_apply_eq h23, hct]; rfl
      intro ⟨k, hk⟩
      have hpow : ∀ n : ℤ, (D.componentPerm ^ n) (crossingSlotEquiv 2 (1, 0)) =
          crossingSlotEquiv 2 (1, 0) ∨
          (D.componentPerm ^ n) (crossingSlotEquiv 2 (1, 0)) = crossingSlotEquiv 2 (1, 3) := by
        have hstep : ∀ x, (x = crossingSlotEquiv 2 (1, 0) ∨ x = crossingSlotEquiv 2 (1, 3)) →
            D.componentPerm x = crossingSlotEquiv 2 (1, 0) ∨
              D.componentPerm x = crossingSlotEquiv 2 (1, 3) := by
          rintro x (rfl | rfl)
          · right; exact hcyc
          · left; exact hcyc2
        have hinv : ∀ x, (x = crossingSlotEquiv 2 (1, 0) ∨ x = crossingSlotEquiv 2 (1, 3)) →
            D.componentPerm⁻¹ x = crossingSlotEquiv 2 (1, 0) ∨
              D.componentPerm⁻¹ x = crossingSlotEquiv 2 (1, 3) := by
          rintro x (rfl | rfl)
          · right; rw [← hcyc2, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · left; rw [← hcyc, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        intro n; induction n using Int.induction_on with
        | zero => left; simp
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]; exact hstep _ ih
        | pred m ih =>
          rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          exact hinv _ ih
      rcases hpow k with heq | heq
      · rw [hk] at heq
        have := (crossingSlotEquiv 2).injective heq; simp at this
      · rw [hk] at heq
        have := (crossingSlotEquiv 2).injective heq; simp at this
    have horb : orbitCount D.componentPerm = 2 := by
      rw [crossingComponentCount_def] at hcross_cc
      rcases D.even_orbitCount_componentPerm with ⟨m, hm⟩
      omega
    let instF : Fintype (Quotient (SameCycle.setoid D.componentPerm)) := Fintype.ofFinite _
    have hf : @Fintype.card (Quotient (SameCycle.setoid D.componentPerm)) instF = 2 := by
      rw [← @Nat.card_eq_fintype_card _ instF, ← orbitCount_def]; exact horb
    let q₁ : Quotient (SameCycle.setoid D.componentPerm) :=
      Quotient.mk _ (crossingSlotEquiv 2 (1, 0))
    let q₂ : Quotient (SameCycle.setoid D.componentPerm) :=
      Quotient.mk _ (crossingSlotEquiv 2 (1, 2))
    let q₃ : Quotient (SameCycle.setoid D.componentPerm) :=
      Quotient.mk _ (crossingSlotEquiv 2 (0, 0))
    have hinj : Function.Injective ![q₁, q₂, q₃] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only at hab
      · rfl
      · exact absurd (Quotient.exact hab) h10
      · exact absurd (Quotient.exact hab) (hns 0 0)
      · exact absurd (Quotient.exact hab.symm) h10
      · rfl
      · exact absurd (Quotient.exact hab) (hns 2 0)
      · exact absurd (Quotient.exact hab.symm) (hns 0 0)
      · exact absurd (Quotient.exact hab.symm) (hns 2 0)
      · rfl
    have h3le : 3 ≤ @Fintype.card (Quotient (SameCycle.setoid D.componentPerm)) instF := by
      simpa using @Fintype.card_le_of_injective _ _ _ instF ![q₁, q₂, q₃] hinj
    omega

private noncomputable def spliceMonogonEdge (D : PDCode 2) (hc : D.componentCount = 1)
    (hhe : D.halfEdge = 1)
    (h23 : D.edgePair.val (crossingSlotEquiv 2 (1, 2)) = crossingSlotEquiv 2 (1, 3)) :
    { D₁ : PDCode 1 //
      ∃ (h : Fin 4) (b : Bool), D₁.reidemeisterOne h b = D ∧
        D₁.componentCount = 1 ∧ D₁.IsPlanar } := by
  have hs0 := two_edgePair_one_zero_mem_zero D hc h23 hhe 0 (Or.inl rfl)
  have hs1 := two_edgePair_one_zero_mem_zero D hc h23 hhe 1 (Or.inr rfl)
  let s₀ := hs0.choose
  let hs₀ : D.edgePair.val (crossingSlotEquiv 2 (1, 0)) = crossingSlotEquiv 2 (0, s₀) :=
    hs0.choose_spec
  let s₁ := hs1.choose
  let hs₁ : D.edgePair.val (crossingSlotEquiv 2 (1, 1)) = crossingSlotEquiv 2 (0, s₁) :=
    hs1.choose_spec
  have hsne : s₀ ≠ s₁ := fun heq ↦ by
    have := D.edgePair.val.injective (hs₀.trans (by rw [heq]; exact hs₁.symm))
    have := (crossingSlotEquiv 2).injective this; simp at this
  have hpartner_in : ∀ x : Fin 4, halfEdgeSuccEquiv 1 (.inl x) ≠ crossingSlotEquiv 2 (0, s₀) →
      halfEdgeSuccEquiv 1 (.inl x) ≠ crossingSlotEquiv 2 (0, s₁) →
      ∃ z : Fin 4,
        D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)) = halfEdgeSuccEquiv 1 (.inl z) := by
    intro x hx0 hx1
    obtain ⟨⟨j, u⟩, hju⟩ := (crossingSlotEquiv 2).surjective
      (D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)))
    by_cases hj0 : j = 0
    · refine ⟨crossingSlotEquiv 1 (0, u), ?_⟩
      rw [← hju, hj0, ← crossingSlotEquiv_succ_castSucc]
      rfl
    · exfalso
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by fin_cases u <;> simp) with
        rfl | rfl | rfl | rfl
      · exact hx0 ((D.edgePair.apply_eq_of_apply_eq hju.symm).symm.trans hs₀)
      · exact hx1 ((D.edgePair.apply_eq_of_apply_eq hju.symm).symm.trans hs₁)
      · have heq := D.edgePair.apply_eq_of_apply_eq hju.symm
        rw [h23, show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last] at heq
        exact Sum.inr_ne_inl ((halfEdgeSuccEquiv 1).injective heq)
      · have heq := D.edgePair.apply_eq_of_apply_eq hju.symm
        rw [D.edgePair.apply_eq_of_apply_eq h23, show (1 : Fin 2) = Fin.last 1 from rfl,
          crossingSlotEquiv_succ_last] at heq
        exact Sum.inr_ne_inl ((halfEdgeSuccEquiv 1).injective heq)
  let h : Fin 4 := crossingSlotEquiv 1 (0, s₀)
  let h' : Fin 4 := crossingSlotEquiv 1 (0, s₁)
  have hh'_ne : h ≠ h' := fun heq ↦ hsne (by
    have := (crossingSlotEquiv 1).injective heq; exact (Prod.ext_iff.mp this).2)
  let f : Fin 4 → Fin 4 := fun x ↦
    if x = h then h'
    else if x = h' then h
    else ((halfEdgeSuccEquiv 1).symm (D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)))).elim
      id (fun _ ↦ x)
  have hf_h : f h = h' := by simp [f]
  have hf_h' : f h' = h := by simp [f, hh'_ne.symm]
  have hf_other : ∀ x : Fin 4, x ≠ h → x ≠ h' →
      halfEdgeSuccEquiv 1 (.inl (f x)) = D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)) := by
    intro x hx0 hx1
    have hx0' : halfEdgeSuccEquiv 1 (.inl x) ≠ crossingSlotEquiv 2 (0, s₀) := fun heq ↦
      hx0 (Sum.inl.inj ((halfEdgeSuccEquiv 1).injective
        (heq.trans (crossingSlotEquiv_succ_castSucc 0 s₀))))
    have hx1' : halfEdgeSuccEquiv 1 (.inl x) ≠ crossingSlotEquiv 2 (0, s₁) := fun heq ↦
      hx1 (Sum.inl.inj ((halfEdgeSuccEquiv 1).injective
        (heq.trans (crossingSlotEquiv_succ_castSucc 0 s₁))))
    obtain ⟨z, hz⟩ := hpartner_in x hx0' hx1'
    have hfx : f x = z := by simp [f, hx0, hx1, hz]
    rw [hfx, hz]
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases hx0 : x = h
    · subst hx0; rw [hf_h, hf_h']
    · by_cases hx1 : x = h'
      · subst hx1; rw [hf_h', hf_h]
      · have hfx_ne0 : f x ≠ h := fun heq ↦ by
          have h1 := hf_other x hx0 hx1
          rw [heq] at h1
          have h1' : crossingSlotEquiv 2 (0, s₀) =
              D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)) := by
            rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc]
            exact h1
          have h2 := D.edgePair.apply_eq_of_apply_eq h1'.symm
          rw [D.edgePair.apply_eq_of_apply_eq hs₀, show (1 : Fin 2) = Fin.last 1 from rfl,
            crossingSlotEquiv_succ_last] at h2
          exact Sum.inr_ne_inl ((halfEdgeSuccEquiv 1).injective h2)
        have hfx_ne1 : f x ≠ h' := fun heq ↦ by
          have h1 := hf_other x hx0 hx1
          rw [heq] at h1
          have h1' : crossingSlotEquiv 2 (0, s₁) =
              D.edgePair.val (halfEdgeSuccEquiv 1 (.inl x)) := by
            rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc]
            exact h1
          have h2 := D.edgePair.apply_eq_of_apply_eq h1'.symm
          rw [D.edgePair.apply_eq_of_apply_eq hs₁, show (1 : Fin 2) = Fin.last 1 from rfl,
            crossingSlotEquiv_succ_last] at h2
          exact Sum.inr_ne_inl ((halfEdgeSuccEquiv 1).injective h2)
        have heq := hf_other (f x) hfx_ne0 hfx_ne1
        rw [hf_other x hx0 hx1, D.edgePair.apply_apply] at heq
        exact Sum.inl.inj ((halfEdgeSuccEquiv 1).injective heq)
  have hf_ne : ∀ x : Fin 4, f x ≠ x := by
    intro x heq
    by_cases hx0 : x = h
    · subst hx0; exact hh'_ne (hf_h.symm.trans heq).symm
    · by_cases hx1 : x = h'
      · subst hx1; exact hh'_ne (hf_h'.symm.trans heq)
      · have h1 := hf_other x hx0 hx1
        rw [heq] at h1
        exact D.edgePair.apply_ne _ h1.symm
  let D₁ : PDCode 1 :=
    { halfEdge := 1
      edgePair := PerfectMatching.ofInvolutive hf_inv hf_ne
      crossinglessComponentCount := 0
      overPair := fun _ ↦ D.overPair 0 }
  have hD₁_eq : D₁.reidemeisterOne h (D.overPair 1) = D := by
    apply PDCode.ext
    · rw [reidemeisterOne_halfEdge, hhe]
      apply Equiv.ext; intro x
      obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv 1).surjective x <;> simp [D₁]
    · apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv 1).surjective x
      · by_cases hy0 : y = h
        · subst hy0
          rw [reidemeisterOne_edgePair_inl_self]
          have h1 := D.edgePair.apply_eq_of_apply_eq hs₀
          rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc,
            show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last] at h1
          exact h1.symm
        · by_cases hy1 : y = D₁.edgePair.val h
          · rw [hy1, reidemeisterOne_edgePair_inl_edgePair]
            have hed : D₁.edgePair.val h = crossingSlotEquiv 1 (0, s₁) := by
              rw [show D₁.edgePair = PerfectMatching.ofInvolutive hf_inv hf_ne from rfl,
                PerfectMatching.ofInvolutive_apply, hf_h]
            have h1 := D.edgePair.apply_eq_of_apply_eq hs₁
            rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc,
              show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last, ← hed] at h1
            exact h1.symm
          · have hy1' : y ≠ h' := fun heq ↦ hy1 (by
              rw [heq, show D₁.edgePair = PerfectMatching.ofInvolutive hf_inv hf_ne from rfl,
                PerfectMatching.ofInvolutive_apply, hf_h])
            rw [reidemeisterOne_edgePair_inl_of_ne D₁ h (D.overPair 1) hy0 hy1]
            have hD₁y : D₁.edgePair.val y = f y :=
              PerfectMatching.ofInvolutive_apply hf_inv hf_ne y
            rw [hD₁y, hf_other y hy0 hy1']
      · rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by fin_cases s <;> simp) with
          rfl | rfl | rfl | rfl
        · rw [reidemeisterOne_edgePair_inr_zero]
          have h1 := hs₀
          rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc,
            show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last] at h1
          exact h1.symm
        · rw [reidemeisterOne_edgePair_inr_one]
          have hed : D₁.edgePair.val h = crossingSlotEquiv 1 (0, s₁) := by
            rw [show D₁.edgePair = PerfectMatching.ofInvolutive hf_inv hf_ne from rfl,
              PerfectMatching.ofInvolutive_apply, hf_h]
          have h1 := hs₁
          rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, crossingSlotEquiv_succ_castSucc,
            show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last] at h1
          rw [hed]
          exact h1.symm
        · rw [reidemeisterOne_edgePair_inr_two]
          have h1 := h23
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last,
            crossingSlotEquiv_succ_last] at h1
          exact h1.symm
        · rw [reidemeisterOne_edgePair_inr_three]
          have h1 := D.edgePair.apply_eq_of_apply_eq h23
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, crossingSlotEquiv_succ_last,
            crossingSlotEquiv_succ_last] at h1
          exact h1.symm
    · have hcc : D.crossinglessComponentCount = 0 :=
        (isConnected_of_componentCount_eq_one D (by decide) hc).2
      simp [D₁, hcc]
    · funext i
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · simpa [D₁] using reidemeisterOne_overPair_castSucc D₁ h (D.overPair 1) 0
      · exact reidemeisterOne_overPair_last D₁ h (D.overPair 1)
  have hcomp₁ : D₁.componentCount = 1 := by
    have heq := (IsReidemeisterMove.reidemeisterOne D₁ h (D.overPair 1)).componentCount_eq
    simpa [hD₁_eq, hc] using heq
  have hplan₁ : D₁.IsPlanar := by
    have hre := reidemeisterEquiv_unknot_of_one D₁ hcomp₁
    exact hre.isPlanar_iff.mpr (isPlanar_of_zero _)
  exact ⟨D₁, h, D.overPair 1, hD₁_eq, hcomp₁, hplan₁⟩

/-- Every planar `2`-crossing unoriented PD-code with `1` link component is Reidemeister equivalent
to `(OrientedPDCode.unknot true).toPDCode`. -/
theorem reidemeisterEquiv_unknot_of_two (D : PDCode 2) (hp : D.IsPlanar)
    (hc : D.componentCount = 1) :
    ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := by
  obtain ⟨D', hDD', hhe, hcc, h23⟩ := exists_monogon_two_three_of_isPlanar_of_two D hp hc
  have hp' : D'.IsPlanar := hDD'.isPlanar_iff.mp hp
  have hc' : D'.componentCount = 1 := hDD'.componentCount_eq.symm.trans hc
  obtain ⟨D₁, h, b, hD₁_eq, hcomp₁, _⟩ := spliceMonogonEdge D' hc' hhe h23
  have h1 : ReidemeisterEquiv D' D₁ := by
    rw [← hD₁_eq]
    exact (reidemeisterEquiv_reidemeisterOne D₁ h b).symm
  exact hDD'.trans (h1.trans (reidemeisterEquiv_unknot_of_one D₁ hcomp₁))

/-- Every unoriented spherical planar PD-code with `n ≤ 2` crossings and `1` link component is
Reidemeister equivalent to `(OrientedPDCode.unknot true).toPDCode`. -/
theorem reidemeisterEquiv_unknot_of_le_two {n : ℕ} (D : PDCode n) (hn : n ≤ 2)
    (hp : D.IsPlanar) (hc : D.componentCount = 1) :
    ReidemeisterEquiv D (OrientedPDCode.unknot true).toPDCode := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact reidemeisterEquiv_unknot_of_zero D hc
  · exact reidemeisterEquiv_unknot_of_one D hc
  · exact reidemeisterEquiv_unknot_of_two D hp hc

end TauCeti.PDCode

namespace TauCeti.OrientedPDCode

private theorem halfEdgeSuccEquiv_zero_inr (s : Fin 4) :
    PDCode.halfEdgeSuccEquiv 0 (.inr s) = s :=
  Fin.ext (by rw [PDCode.halfEdgeSuccEquiv_apply_inr_val, mul_zero, add_zero])

private theorem adjoinKink_halfEdge_eq_one (o b : Bool) :
    (empty.adjoinKink o b).halfEdge = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨y | s, rfl⟩ := (PDCode.halfEdgeSuccEquiv 0).surjective x
  · exact y.elim0
  · have h1 : (empty.adjoinKink o b).toPDCode.crossing (Fin.last 0) s =
        PDCode.halfEdgeSuccEquiv 0 (.inr s) := by
      rw [toPDCode_adjoinKink, PDCode.adjoinKink_crossing_last]
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last] at h1
    exact h1

private theorem adjoinKink_empty_rotate_twice :
    (((empty.adjoinKink true true).rotateCrossing 0).rotateCrossing 0).relabel
      (((empty.adjoinKink true true).rotateCrossing 0).rotateCrossing 0).halfEdge.symm
      (Equiv.refl _) = empty.adjoinKink false true := by
  let D₀ := empty.adjoinKink true true
  let D₂ := (D₀.rotateCrossing 0).rotateCrossing 0
  have hD₀he : D₀.halfEdge = 1 := adjoinKink_halfEdge_eq_one true true
  have hD₁rot (t : Fin 4) : (D₀.rotateCrossing 0).halfEdge t = t + 1 := by
    nth_rw 1 [← PDCode.crossingSlotEquiv_one_apply t]
    rw [← PDCode.crossingSlotEquiv_one_apply (t + 1), toPDCode_rotateCrossing]
    exact (D₀.toPDCode.rotateCrossing_crossing_self 0 t).trans (by rw [hD₀he, Perm.coe_one, id_eq])
  have hD₂cr (s : Fin 4) : D₂.halfEdge s = s + 2 := by
    have h2 : D₂.halfEdge s = (D₀.rotateCrossing 0).halfEdge (s + 1) := by
      dsimp only [D₂]
      nth_rw 1 [← PDCode.crossingSlotEquiv_one_apply s]
      rw [← PDCode.crossingSlotEquiv_one_apply (s + 1), toPDCode_rotateCrossing]
      exact (D₀.rotateCrossing 0).toPDCode.rotateCrossing_crossing_self 0 s
    rw [h2, hD₁rot (s + 1)]
    fin_cases s <;> decide
  have hD₂symm (s : Fin 4) : D₂.toPDCode.halfEdge.symm s = s + 2 :=
    D₂.toPDCode.halfEdge.symm_apply_eq.mpr
      (by rw [show D₂.toPDCode.halfEdge (s + 2) = D₂.halfEdge (s + 2) from rfl, hD₂cr];
          fin_cases s <;> decide)
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · rw [relabel_toPDCode, PDCode.relabel_halfEdge_symm_halfEdge]
      exact (adjoinKink_halfEdge_eq_one false true).symm
    · apply Subtype.ext; apply Equiv.ext; intro s
      have hD₂ep : D₂.toPDCode.edgePair = D₀.toPDCode.edgePair := by simp [D₂]
      rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, hD₂ep, toPDCode_adjoinKink, toPDCode_adjoinKink, hD₂cr,
        ← halfEdgeSuccEquiv_zero_inr (s + 2)]
      conv_rhs => rw [← halfEdgeSuccEquiv_zero_inr s]
      rw [PDCode.adjoinKink_edgePair_inr, PDCode.adjoinKink_edgePair_inr]
      change D₂.toPDCode.halfEdge.symm (PDCode.halfEdgeSuccEquiv 0 (.inr _)) =
        PDCode.halfEdgeSuccEquiv 0 (.inr _)
      simp only [halfEdgeSuccEquiv_zero_inr, hD₂symm, PDCode.slotSmoothing_true]
      fin_cases s <;> decide
    · simp
    · funext i; obtain rfl : i = 0 := Fin.ext (by omega)
      simp
  · funext s
    have hD₂or : D₂.orientation = D₀.orientation := by simp [D₂]
    rw [relabel_orientation, Equiv.symm_symm, hD₂cr, hD₂or,
      ← halfEdgeSuccEquiv_zero_inr (s + 2)]
    conv_rhs => rw [← halfEdgeSuccEquiv_zero_inr s]
    rw [orientation_adjoinKink_inr, orientation_adjoinKink_inr]
    fin_cases s <;> decide
  · simp

/-- On $S^2$, the two oriented crossing-free unknots `unknot false` and `unknot true` are
oriented Reidemeister equivalent via a figure-eight flip (`adjoinKink` followed by two quarter-turn
crossing rotations and kink removal). -/
theorem reidemeisterEquiv_unknot_false_true :
    ReidemeisterEquiv (unknot false) (unknot true) := by
  have hL : ReidemeisterEquiv (unknot false) (empty.adjoinKink false true) := by
    rw [← empty_adjoinCircle_eq_unknot false]
    exact reidemeisterEquiv_adjoinKink empty false true
  have hR : ReidemeisterEquiv (empty.adjoinKink true true) (unknot true) := by
    rw [← empty_adjoinCircle_eq_unknot true]
    exact (reidemeisterEquiv_adjoinKink empty true true).symm
  have hM : ReidemeisterEquiv (empty.adjoinKink true true) (empty.adjoinKink false true) := by
    rw [← adjoinKink_empty_rotate_twice]
    exact (reidemeisterEquiv_rotateCrossing _ 0).trans
      ((reidemeisterEquiv_rotateCrossing _ 0).trans (reidemeisterEquiv_relabel _ _ _))
  exact hL.trans (hM.symm.trans hR)

/-- Orientation of the crossing-free unknot target does not affect oriented Reidemeister equivalence
on $S^2$. -/
theorem reidemeisterEquiv_unknot_iff {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    ReidemeisterEquiv D (unknot o) ↔ ReidemeisterEquiv D (unknot true) := by
  cases o
  · exact ⟨fun h ↦ h.trans reidemeisterEquiv_unknot_false_true,
      fun h ↦ h.trans reidemeisterEquiv_unknot_false_true.symm⟩
  · exact Iff.rfl

private theorem reidemeisterEquiv_unknot_of_zero (D : OrientedPDCode 0)
    (hc : D.componentCount = 1) : ReidemeisterEquiv D (unknot true) := by
  have hcc : D.crossinglessComponents.card = 1 := by
    rw [card_crossinglessComponents]
    simpa [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero] using hc
  obtain ⟨o, ho⟩ := Multiset.card_eq_one.mp hcc
  have heq : D = unknot o := OrientedPDCode.ext
    (PDCode.ext (Equiv.ext (·.elim0)) (Subtype.ext (Equiv.ext (·.elim0)))
      (by rw [← D.card_crossinglessComponents, ← (unknot o).card_crossinglessComponents,
        ho, crossinglessComponents_unknot]) (funext (·.elim0)))
    (funext (·.elim0)) (ho.trans (crossinglessComponents_unknot o).symm)
  rw [heq]
  exact (reidemeisterEquiv_unknot_iff (unknot o) o).mp (ReidemeisterEquiv.refl _)

private theorem reidemeisterEquiv_unknot_of_one (D : OrientedPDCode 1)
    (hc : D.componentCount = 1) : ReidemeisterEquiv D (unknot true) := by
  let D₀ := D.relabel D.halfEdge.symm (Equiv.refl _)
  have hrel : ReidemeisterEquiv D D₀ := reidemeisterEquiv_relabel D D.halfEdge.symm (Equiv.refl _)
  have hD₀he : D₀.toPDCode.halfEdge = 1 := by
    rw [relabel_toPDCode]
    exact PDCode.relabel_halfEdge_symm_halfEdge D.toPDCode
  have hD₀cc : D₀.crossinglessComponents = 0 := by
    have h0 := (PDCode.isConnected_of_componentCount_eq_one D.toPDCode (by decide) hc).2
    rw [← D.card_crossinglessComponents, Multiset.card_eq_zero] at h0
    simp [D₀, h0]
  have hD₀comp : D₀.componentCount = 1 := by simpa [D₀] using hc
  have hpm : IsPerfectMatching D₀.toPDCode.edgePair.val := by
    rw [isPerfectMatching_iff]
    exact ⟨D₀.edgePair.apply_apply, D₀.edgePair.apply_ne⟩
  have hfrom_canon : ∀ (E : OrientedPDCode 1),
      E.toPDCode.halfEdge = 1 → E.crossinglessComponents = 0 →
      E.toPDCode.edgePair.val = Equiv.swap 0 1 * Equiv.swap 2 3 →
      ReidemeisterEquiv E (unknot true) := by
    intro E hEhe hEcc hEep
    let o := !E.orientation 0
    let b := E.overPair 0
    have ho0 : E.orientation 0 = !o := by simp [o]
    have ho1 : E.orientation 1 = o := by
      have h01 := E.orientation_edgePair 0
      have hep0 : E.edgePair.val 0 = 1 := by rw [hEep]; decide
      rw [hep0, ho0] at h01
      simpa using h01
    have ho2 : E.orientation 2 = o := by
      have h02 := E.orientation_oppositeCrossingSlot 0 0
      simp only [hEhe, Perm.coe_one, id_eq, PDCode.crossingSlotEquiv_one_apply,
        PDCode.oppositeCrossingSlot_apply, Fin.isValue] at h02
      rw [show (0 : Fin 4) + 2 = 2 by decide, ho0] at h02
      simpa using h02
    have ho3 : E.orientation 3 = !o := by
      have h13 := E.orientation_oppositeCrossingSlot 0 1
      simp only [hEhe, Perm.coe_one, id_eq, PDCode.crossingSlotEquiv_one_apply,
        PDCode.oppositeCrossingSlot_apply, Fin.isValue] at h13
      rw [show (1 : Fin 4) + 2 = 3 by decide, ho1] at h13
      exact h13
    have hEq : E = empty.adjoinKink o b := by
      apply OrientedPDCode.ext
      · apply PDCode.ext
        · rw [hEhe]; exact (adjoinKink_halfEdge_eq_one o b).symm
        · apply Subtype.ext; rw [hEep]; apply Equiv.ext; intro s
          rw [toPDCode_adjoinKink]
          conv_rhs => rw [← halfEdgeSuccEquiv_zero_inr s]
          rw [PDCode.adjoinKink_edgePair_inr, halfEdgeSuccEquiv_zero_inr, PDCode.slotSmoothing_true]
        · simp only [toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
          rw [← E.card_crossinglessComponents, hEcc, ← empty.card_crossinglessComponents,
            crossinglessComponents_empty]
        · funext i; obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
          rw [toPDCode_adjoinKink, PDCode.adjoinKink_overPair, Fin.snoc_last]; rfl
      · funext s
        conv_rhs => rw [← halfEdgeSuccEquiv_zero_inr s, orientation_adjoinKink_inr]
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by fin_cases s <;> simp) with
          rfl | rfl | rfl | rfl <;> simp [ho0, ho1, ho2, ho3]
      · simp [hEcc]
    rw [hEq]
    have hre : ReidemeisterEquiv (empty.adjoinKink o b) (unknot o) := by
      rw [← empty_adjoinCircle_eq_unknot o]
      exact (reidemeisterEquiv_adjoinKink empty o b).symm
    exact (reidemeisterEquiv_unknot_iff (empty.adjoinKink o b) o).mp hre
  rcases (isPerfectMatching_fin_four_iff D₀.toPDCode.edgePair.val).mp hpm with h | h | h
  · exact hrel.trans (hfrom_canon D₀ hD₀he hD₀cc h)
  · exfalso
    have hct : D₀.toPDCode.crossingTurn = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      apply Equiv.ext; intro x
      have hc0 := D₀.toPDCode.crossingTurn_crossing 0 x
      rw [hD₀he, Perm.coe_one, id_eq, PDCode.crossingSlotEquiv_one_apply, PDCode.crossing_apply,
        hD₀he, Perm.coe_one, id_eq, PDCode.crossingSlotEquiv_one_apply,
        PDCode.oppositeCrossingSlot_apply] at hc0
      rw [hc0]
      fin_cases x <;> decide
    have hcp : D₀.toPDCode.componentPerm = 1 := by
      rw [PDCode.componentPerm_def, hct, h]
      ext x; fin_cases x <;> decide
    have h2 : D₀.componentCount = 2 := by
      rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def, hcp, orbitCount_one,
        ← D₀.card_crossinglessComponents, hD₀cc, Nat.card_fin]
      norm_num
    omega
  · let D₁ := (D₀.rotateCrossing 0).relabel (D₀.rotateCrossing 0).halfEdge.symm (Equiv.refl _)
    have h1 : ReidemeisterEquiv D₀ D₁ :=
      (reidemeisterEquiv_rotateCrossing D₀ 0).trans (reidemeisterEquiv_relabel _ _ _)
    have hD₁he : D₁.toPDCode.halfEdge = 1 := by
      rw [relabel_toPDCode]
      exact PDCode.relabel_halfEdge_symm_halfEdge (D₀.rotateCrossing 0).toPDCode
    have hD₁cc : D₁.crossinglessComponents = 0 := by simp [D₁, hD₀cc]
    have hD₁ep : D₁.toPDCode.edgePair.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by
      apply Equiv.ext; intro x
      have hhe_eq : (D₀.toPDCode.rotateCrossing 0).halfEdge =
          ⟨(· + 1), (· - 1), fun t ↦ by simp, fun t ↦ by simp⟩ := by
        apply Equiv.ext; intro t
        let t' : Fin 4 := ⟨t.val, t.isLt⟩
        have hself := D₀.toPDCode.rotateCrossing_crossing_self 0 t'
        rw [PDCode.crossingSlotEquiv_one_apply, PDCode.crossingSlotEquiv_one_apply,
          hD₀he, Perm.coe_one, id_eq] at hself
        exact hself
      rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, toPDCode_rotateCrossing, PDCode.rotateCrossing_edgePair, h, hhe_eq]
      fin_cases x <;> decide
    exact hrel.trans (h1.trans (hfrom_canon D₁ hD₁he hD₁cc hD₁ep))

private theorem toPDCode_rotateCrossing_iterate {n : ℕ} (D : OrientedPDCode n) (j : Fin n)
    (m : ℕ) : (Nat.iterate (fun F ↦ F.rotateCrossing j) m D).toPDCode =
      Nat.iterate (fun F ↦ F.rotateCrossing j) m D.toPDCode := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toPDCode_rotateCrossing, ih]

private theorem reidemeisterEquiv_unknot_of_two (D : OrientedPDCode 2) (hk : D.IsPlanarKnot) :
    ReidemeisterEquiv D (unknot true) := by
  obtain ⟨hp, hc⟩ := D.isPlanarKnot_iff.mp hk
  obtain ⟨i, s, his⟩ := PDCode.exists_monogon_of_isPlanar_of_two D.toPDCode hp hc
  let cross₀ : Fin 2 ≃ Fin 2 := if i = 1 then Equiv.refl _ else Equiv.swap 0 1
  let D₁ := D.relabel (Equiv.refl _) cross₀
  have hcross₁ : cross₀.symm 1 = i := by fin_cases i <;> decide
  have h1s : D₁.toPDCode.edgePair.val (D₁.toPDCode.crossing 1 s) =
      D₁.toPDCode.crossing 1 (s + 1) := by
    rw [relabel_toPDCode, PDCode.crossing_relabel, PDCode.crossing_relabel,
      PDCode.relabel_edgePair, PerfectMatching.congr_val_apply]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    rw [hcross₁, his]
  let k : ℕ := ((s + 2).val) % 4
  have hrot_re : ∀ (m : ℕ) (E : OrientedPDCode 2) (j : Fin 2),
      ReidemeisterEquiv E (Nat.iterate (fun F ↦ F.rotateCrossing j) m E) := fun m E j ↦ by
    induction m with
    | zero => exact .refl E
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (reidemeisterEquiv_rotateCrossing _ j)
  let D₂ := Nat.iterate (fun F ↦ F.rotateCrossing 1) k D₁
  have hD₂_toPD : D₂.toPDCode = Nat.iterate (fun F ↦ F.rotateCrossing 1) k D₁.toPDCode :=
    toPDCode_rotateCrossing_iterate D₁ 1 k
  have h2_mon : D₂.toPDCode.edgePair.val (D₂.toPDCode.crossing 1 2) =
      D₂.toPDCode.crossing 1 3 := by
    rw [hD₂_toPD, PDCode.rotateCrossing_iterate_edgePair, PDCode.rotateCrossing_iterate_crossing,
      PDCode.rotateCrossing_iterate_crossing]
    have hk4 : (⟨k % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s + 2 := by fin_cases s <;> decide
    rw [hk4]
    have ha1 : (2 : Fin 4) + (s + 2) = s := by fin_cases s <;> decide
    have ha2 : (3 : Fin 4) + (s + 2) = s + 1 := by fin_cases s <;> decide
    rwa [ha1, ha2]
  let D₃ := D₂.relabel D₂.halfEdge.symm (Equiv.refl _)
  have hD₃_re : ReidemeisterEquiv D D₃ :=
    (reidemeisterEquiv_relabel D _ _).trans
      ((hrot_re k D₁ 1).trans (reidemeisterEquiv_relabel D₂ _ _))
  have hD₃_pd : D₃.toPDCode = D₂.toPDCode.relabel D₂.toPDCode.halfEdge.symm (Equiv.refl _) :=
    D₂.relabel_toPDCode D₂.halfEdge.symm (Equiv.refl _)
  have hD₃_he : D₃.toPDCode.halfEdge = 1 := by
    rw [hD₃_pd]
    exact PDCode.relabel_halfEdge_symm_halfEdge D₂.toPDCode
  have hD₃_comp : D₃.componentCount = 1 := hD₃_re.componentCount_eq.symm.trans hc
  have hD₃_23 : D₃.toPDCode.edgePair.val (PDCode.crossingSlotEquiv 2 (1, 2)) =
      PDCode.crossingSlotEquiv 2 (1, 3) := by
    have hc2 : D₃.toPDCode.crossing 1 2 = PDCode.crossingSlotEquiv 2 (1, 2) := by
      rw [hD₃_pd]; exact PDCode.relabel_halfEdge_symm_crossing D₂.toPDCode 1 2
    have hc3 : D₃.toPDCode.crossing 1 3 = PDCode.crossingSlotEquiv 2 (1, 3) := by
      rw [hD₃_pd]; exact PDCode.relabel_halfEdge_symm_crossing D₂.toPDCode 1 3
    rw [← hc2, ← hc3, hD₃_pd, PDCode.crossing_relabel, PDCode.crossing_relabel,
      PDCode.relabel_edgePair, PerfectMatching.congr_val_apply_apply]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    exact congrArg D₂.toPDCode.halfEdge.symm h2_mon
  obtain ⟨D₄_pd, h4, b4, hD₄_pd_eq, hcomp₄, _⟩ :=
    PDCode.spliceMonogonEdge D₃.toPDCode hD₃_comp hD₃_he hD₃_23
  have hcc3 : D₃.crossinglessComponents = 0 := by
    have h0 := (PDCode.isConnected_of_componentCount_eq_one D₃.toPDCode (by decide) hD₃_comp).2
    rw [← D₃.card_crossinglessComponents, Multiset.card_eq_zero] at h0
    exact h0
  have hor0 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl h4)) =
      !D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 0)) := by
    have := D₃.orientation_edgePair (PDCode.halfEdgeSuccEquiv 1 (.inl h4))
    rw [← hD₄_pd_eq, PDCode.reidemeisterOne_edgePair_inl_self] at this
    rw [this, Bool.not_not]
  have hor1 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl (D₄_pd.edgePair.val h4))) =
      !D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 1)) := by
    have := D₃.orientation_edgePair (PDCode.halfEdgeSuccEquiv 1 (.inl (D₄_pd.edgePair.val h4)))
    rw [← hD₄_pd_eq, PDCode.reidemeisterOne_edgePair_inl_edgePair] at this
    rw [this, Bool.not_not]
  have hor2 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 2)) =
      !D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 0)) := by
    have := D₃.orientation_oppositeCrossingSlot 1 0
    rw [hD₃_he, Perm.coe_one, id_eq, PDCode.oppositeCrossingSlot_apply,
      show (0 : Fin 4) + 2 = 2 by decide, show (1 : Fin 2) = Fin.last 1 from rfl,
      PDCode.crossingSlotEquiv_succ_last, PDCode.crossingSlotEquiv_succ_last] at this
    exact this
  have hor3 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 3)) =
      !D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 1)) := by
    have := D₃.orientation_oppositeCrossingSlot 1 1
    rw [hD₃_he, Perm.coe_one, id_eq, PDCode.oppositeCrossingSlot_apply,
      show (1 : Fin 4) + 2 = 3 by decide, show (1 : Fin 2) = Fin.last 1 from rfl,
      PDCode.crossingSlotEquiv_succ_last, PDCode.crossingSlotEquiv_succ_last] at this
    exact this
  have hor23 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 3)) =
      !D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 2)) := by
    have := D₃.orientation_edgePair (PDCode.halfEdgeSuccEquiv 1 (.inr 2))
    rw [← PDCode.crossingSlotEquiv_succ_last 2] at this
    change D₃.orientation (D₃.toPDCode.edgePair.val (PDCode.crossingSlotEquiv 2 (1, 2))) =
      !D₃.orientation (PDCode.crossingSlotEquiv 2 (1, 2)) at this
    rw [hD₃_23, show (1 : Fin 2) = Fin.last 1 from rfl, PDCode.crossingSlotEquiv_succ_last,
      PDCode.crossingSlotEquiv_succ_last] at this
    exact this
  have h12 : D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 1)) =
      D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 2)) := Bool.not_inj (hor3.symm.trans hor23)
  let D₄ : OrientedPDCode 1 :=
    { toPDCode := D₄_pd
      orientation := fun x ↦ D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl x))
      orientation_edgePair := fun x ↦ by
        by_cases hx : x = h4
        · rw [hx, hor0, hor1, h12, hor2]
        · by_cases hx' : x = D₄_pd.edgePair.val h4
          · rw [hx', D₄_pd.edgePair.apply_apply, hor0, hor1, h12, hor2]; simp
          · have hkeep := PDCode.reidemeisterOne_edgePair_inl_of_ne D₄_pd h4 b4 hx hx'
            rw [hD₄_pd_eq] at hkeep
            rw [← hkeep]
            exact D₃.orientation_edgePair (PDCode.halfEdgeSuccEquiv 1 (.inl x))
      orientation_oppositeCrossingSlot := fun i s ↦ by
        have hor := D₃.orientation_oppositeCrossingSlot i.castSucc s
        have h4he : D₄_pd.halfEdge = 1 := by
          have := congrArg PDCode.halfEdge hD₄_pd_eq
          rw [PDCode.reidemeisterOne_halfEdge, hD₃_he] at this
          apply Equiv.ext; intro x
          have hx := DFunLike.congr_fun this (PDCode.halfEdgeSuccEquiv 1 (.inl x))
          simpa [Equiv.permCongr_apply] using hx
        rw [h4he, Perm.coe_one, id_eq]
        rw [hD₃_he, Perm.coe_one, id_eq] at hor
        simp only [PDCode.crossingSlotEquiv_succ_castSucc] at hor
        exact hor
      crossinglessComponents := 0
      card_crossinglessComponents := by
        have hcc4 : D₄_pd.crossingComponentCount + D₄_pd.crossinglessComponentCount = 1 := by
          rw [← PDCode.componentCount_eq, hcomp₄]
        have hpos : 0 < D₄_pd.crossingComponentCount := D₄_pd.crossingComponentCount_pos (by decide)
        have h0 : D₄_pd.crossinglessComponentCount = 0 := by omega
        simp [h0] }
  have hD₄_eq : D₄.reidemeisterOne h4 b4 = D₃ := by
    apply OrientedPDCode.ext
    · rw [toPDCode_reidemeisterOne]; exact hD₄_pd_eq
    · funext x
      obtain ⟨y | s, rfl⟩ := (PDCode.halfEdgeSuccEquiv 1).surjective x
      · exact orientation_reidemeisterOne_inl D₄ h4 b4 y
      · have h0_eq :
            (!D₄.orientation h4) = D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 0)) := by
          change (!D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl h4))) = _
          rw [hor0]; simp
        have h1_eq : D₄.orientation h4 = D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 1)) := by
          change D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl h4)) = _
          rw [hor0, h12, hor2]
        have h2_eq : D₄.orientation h4 = D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 2)) := by
          change D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inl h4)) = _
          rw [hor0, hor2]
        have h3_eq : (!D₄.orientation h4) = D₃.orientation (PDCode.halfEdgeSuccEquiv 1 (.inr 3)) :=
          (congrArg not h1_eq).trans hor3.symm
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by fin_cases s <;> simp) with
          rfl | rfl | rfl | rfl
        · rw [orientation_reidemeisterOne_zero]; exact h0_eq
        · rw [orientation_reidemeisterOne_one]; exact h1_eq
        · rw [orientation_reidemeisterOne_two]; exact h2_eq
        · rw [orientation_reidemeisterOne_three]; exact h3_eq
    · simp [D₄, hcc3]
  have h34 : ReidemeisterEquiv D₃ D₄ := by
    rw [← hD₄_eq]
    exact (reidemeisterEquiv_reidemeisterOne D₄ h4 b4).symm
  exact hD₃_re.trans (h34.trans (reidemeisterEquiv_unknot_of_one D₄ hcomp₄))

/-- Every oriented spherical planar knot diagram with `n ≤ 2` crossings is oriented Reidemeister
equivalent to `unknot true`. -/
theorem reidemeisterEquiv_unknot_of_le_two {n : ℕ} (D : OrientedPDCode n) (hn : n ≤ 2)
    (hk : D.IsPlanarKnot) : ReidemeisterEquiv D (unknot true) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact reidemeisterEquiv_unknot_of_zero D (D.isPlanarKnot_iff.mp hk).2
  · exact reidemeisterEquiv_unknot_of_one D (D.isPlanarKnot_iff.mp hk).2
  · exact reidemeisterEquiv_unknot_of_two D hk

end TauCeti.OrientedPDCode
