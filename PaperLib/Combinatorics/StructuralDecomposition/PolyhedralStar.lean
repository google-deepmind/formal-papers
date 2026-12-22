module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMap

/-!
# Vertex-Star Boundary Cycles, Degree-3 Triangles, and the Tetrahedral Map

Extends `SimpleGraph.PolyhedralMap` with:
* Cycle-list utilities (`SimpleGraph.permCycleList`) for permutations on finite dart sets;
* The vertex-star simple boundary cycle theorem (`SimpleGraph.PolyhedralMap.exists_neighbor_cycle`);
* The degree-$3$ facial triangle characterization
  (`SimpleGraph.PolyhedralMap.faceSize_eq_three_of_degree_three_adj`);
* The explicit $12$-dart tetrahedral polyhedral map (`SimpleGraph.tetrahedronMap`) and its
  $1$-skeleton isomorphism with `completeGraph (Fin 4)`.
-/

@[expose] public section

namespace SimpleGraph

section CycleListHelpers

open Equiv Equiv.Perm

variable {D : Type}

/-- Exact cyclic orbit list `[d, σ d, ..., σ^(k-1) d]` of a dart `d` under a permutation `σ`,
where `k = ({e : D | σ.SameCycle d e} : Set D).ncard`. -/
noncomputable def permCycleList (σ : Perm D) (d : D) : List D :=
  (List.range ({e : D | σ.SameCycle d e} : Set D).ncard).map fun i ↦ (σ ^ i) d

theorem permCycleList_length (σ : Perm D) (d : D) :
    (permCycleList σ d).length = ({e : D | σ.SameCycle d e} : Set D).ncard := by
  simp [permCycleList]

@[simp]
theorem permCycleList_getElem (σ : Perm D) (d : D) (i : ℕ)
    (hi : i < (permCycleList σ d).length) :
    (permCycleList σ d)[i]'hi = (σ ^ i) d := by
  simp [permCycleList]

theorem mem_permCycleList_iff [Finite D] (σ : Perm D) (d e : D) :
    e ∈ permCycleList σ d ↔ σ.SameCycle d e := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let orb : Set D := {x : D | σ.SameCycle d x}
  have hex : ∃ n : ℕ, 0 < n ∧ (σ ^ n) d = d := by
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    exact ⟨orderOf σ, orderOf_pos_iff.mpr hfin, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  let p := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_eq : (σ ^ p) d = d := (Nat.find_spec hex).2
  have hinj : ∀ i < p, ∀ j < p, (σ ^ i) d = (σ ^ j) d → i = j := by
    intro i hi j hj hEq
    wlog hle : i ≤ j generalizing i j
    · exact (this j hj i hi hEq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : 0 < j - i := by omega
    have hltp : j - i < p := by omega
    have hfix : (σ ^ (j - i)) d = d := by
      have : (σ ^ i) ((σ ^ (j - i)) d) = (σ ^ i) d := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]; exact hEq.symm
      exact (σ ^ i).injective this
    exact Nat.find_min hex hltp ⟨hlt, hfix⟩
  have hmod : ∀ n : ℕ, (σ ^ n) d = (σ ^ (n % p)) d := by
    intro n
    have hq : ∀ q : ℕ, (σ ^ (p * q + n % p)) d = (σ ^ (n % p)) d := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, pow_add, Perm.mul_apply, hp_eq, ih]
    calc (σ ^ n) d = (σ ^ (p * (n / p) + n % p)) d := by rw [Nat.div_add_mod]
      _ = (σ ^ (n % p)) d := hq (n / p)
  have hcard_eq : orb.ncard = p := by
    let Sfin : Finset D := (Finset.range p).image fun i ↦ (σ ^ i) d
    have hbi : orb = (Sfin : Set D) := by
      ext x
      simp only [orb, Sfin, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hsc
        obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
        exact ⟨n % p, Nat.mod_lt n hp_pos, (hmod n).symm⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, by simp⟩
    rw [hbi, Set.ncard_coe_finset, Finset.card_image_of_injOn (fun i hi j hj h ↦
      hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h), Finset.card_range]
  simp only [permCycleList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, by simp⟩
  · intro hsc
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    exact ⟨n % p, hcard_eq.symm ▸ Nat.mod_lt n hp_pos, (hmod n).symm⟩

theorem permCycleList_nodup [Finite D] (σ : Perm D) (d : D) : (permCycleList σ d).Nodup := by
  classical
  have := Fintype.ofFinite D
  let orb : Set D := {x : D | σ.SameCycle d x}
  have hex : ∃ n : ℕ, 0 < n ∧ (σ ^ n) d = d :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  let p : ℕ := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_eq : (σ ^ p) d = d := (Nat.find_spec hex).2
  have hinj : ∀ i < p, ∀ j < p, (σ ^ i) d = (σ ^ j) d → i = j := by
    intro i hi j hj hEq
    wlog hle : i ≤ j generalizing i j
    · exact (this j hj i hi hEq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : 0 < j - i := by omega
    have hltp : j - i < p := by omega
    have hfix : (σ ^ (j - i)) d = d := by
      have : (σ ^ i) ((σ ^ (j - i)) d) = (σ ^ i) d := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]; exact hEq.symm
      exact (σ ^ i).injective this
    exact Nat.find_min hex hltp ⟨hlt, hfix⟩
  have hmod : ∀ n : ℕ, (σ ^ n) d = (σ ^ (n % p)) d := by
    intro n
    have hq : ∀ q : ℕ, (σ ^ (p * q + n % p)) d = (σ ^ (n % p)) d := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, pow_add, Perm.mul_apply, hp_eq, ih]
    calc (σ ^ n) d = (σ ^ (p * (n / p) + n % p)) d := by rw [Nat.div_add_mod]
      _ = (σ ^ (n % p)) d := hq (n / p)
  have hcard_eq : orb.ncard = p := by
    let Sfin : Finset D := (Finset.range p).image fun i ↦ (σ ^ i) d
    have hbi : orb = (Sfin : Set D) := by
      ext x
      simp only [orb, Sfin, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hsc
        obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
        exact ⟨n % p, Nat.mod_lt n hp_pos, (hmod n).symm⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, by simp⟩
    rw [hbi, Set.ncard_coe_finset, Finset.card_image_of_injOn (fun i hi j hj h ↦
      hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h), Finset.card_range]
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  have hi' : i < p := by simpa [permCycleList_length, orb, hcard_eq] using hi
  have hj' : j < p := by simpa [permCycleList_length, orb, hcard_eq] using hj
  have hpow : (σ ^ i) d = (σ ^ j) d := by simpa [permCycleList] using hEq
  exact Fin.ext (hinj i hi' j hj' hpow)

theorem permCycleList_pow_length [Finite D] (σ : Perm D) (d : D) :
    (σ ^ (permCycleList σ d).length) d = d := by
  classical
  let k := (permCycleList σ d).length
  have hk_eq : k = ({e : D | σ.SameCycle d e} : Set D).ncard := permCycleList_length σ d
  have hmem : (σ ^ k) d ∈ permCycleList σ d :=
    (mem_permCycleList_iff σ d _).mpr ⟨k, by simp⟩
  obtain ⟨i, hi, hiEq⟩ := List.mem_map.mp hmem
  rw [List.mem_range, ← hk_eq] at hi
  have hi_zero : i = 0 := by
    by_contra hne
    have hsub : k - i < k := by omega
    have h1 : (σ ^ (k - i)) d = d := by
      have : (σ ^ i) ((σ ^ (k - i)) d) = (σ ^ i) d := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
        exact hiEq.symm
      exact (σ ^ i).injective this
    have hnodup := permCycleList_nodup σ d
    rw [List.nodup_iff_injective_getElem] at hnodup
    have h0 : 0 < (permCycleList σ d).length := Nat.zero_lt_of_lt hi
    have hget : (permCycleList σ d)[k - i]'hsub = (permCycleList σ d)[0]'h0 := by
      simp [permCycleList, h1]
    have hfin : (⟨k - i, hsub⟩ : Fin (permCycleList σ d).length) = ⟨0, h0⟩ := hnodup hget
    have hval : k - i = 0 := congrArg Fin.val hfin
    omega
  subst hi_zero
  simpa using hiEq.symm

/-- Generalized orbit-closure lemma when `ρ'` and `α'` agree with `ρ` and `α` outside `S`. -/
theorem sameOrbit_closure_of_induce_preconnected_both [Finite D] {ρ ρ' α α' : Perm D}
    (hα : Function.Involutive α) (hα' : Function.Involutive α') {S : Set (dartVert ρ)}
    (hpre : ((dartGraph ρ α).induce Sᶜ).Preconnected)
    (hrot : ∀ d : D, dartVertMk ρ d ∉ S → ρ' d = ρ d)
    (hinv : ∀ d : D, dartVertMk ρ d ∉ S → α' d = α d)
    {d₁ d₂ : D} (hd₁ : dartVertMk ρ d₁ ∉ S) (hd₂ : dartVertMk ρ d₂ ∉ S) :
    MulAction.orbitRel (Subgroup.closure ({ρ', α'} : Set (Perm D))) D d₁ d₂ := by
  let G : Subgroup (Perm D) := Subgroup.closure ({ρ', α'} : Set (Perm D))
  have hρ'_mem : ρ' ∈ G := Subgroup.subset_closure (by simp)
  have hα'_mem : α' ∈ G := Subgroup.subset_closure (by simp)
  have hsame_v : ∀ {x y : D}, dartVertMk ρ x ∉ S → ρ.SameCycle x y →
      MulAction.orbitRel G D x y := by
    intro x y hx hxy
    rw [sameCycle_iff_exists_nat_pow] at hxy
    obtain ⟨k, rfl⟩ := hxy
    have hpow : (ρ' ^ k) x = (ρ ^ k) x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        apply hrot
        have heq : dartVertMk ρ ((ρ ^ k) x) = dartVertMk ρ x :=
          dartVertMk_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp⟩)
        rwa [heq]
    exact ⟨⟨(ρ' ^ k)⁻¹, inv_mem (pow_mem hρ'_mem k)⟩, by
      change ((ρ' ^ k)⁻¹ : Perm D) ((ρ ^ k) x) = x
      rw [← hpow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
  obtain ⟨w⟩ := hpre ⟨dartVertMk ρ d₁, hd₁⟩ ⟨dartVertMk ρ d₂, hd₂⟩
  have hwalk : ∀ {u v : {x : dartVert ρ // x ∈ Sᶜ}},
      ((dartGraph ρ α).induce Sᶜ).Walk u v →
        ∀ {x y : D}, dartVertMk ρ x = u.val → dartVertMk ρ y = v.val →
          MulAction.orbitRel G D x y := by
    intro u v p
    induction p with
    | @nil u =>
      intro x y hx hy
      exact hsame_v (hx.symm ▸ u.property) (dartVertMk_eq_iff.mp (hx.trans hy.symm))
    | @cons u v w hadj q ih =>
      intro x y hx hy
      obtain ⟨_, d, hdu, hdv⟩ := (dartGraph_adj_iff hα).mp hadj
      change dartVertMk ρ d = u.val at hdu
      change dartVertMk ρ (α d) = v.val at hdv
      have h1 : MulAction.orbitRel G D x d :=
        hsame_v (hx.symm ▸ u.property) (dartVertMk_eq_iff.mp (hx.trans hdu.symm))
      have hdα' : α' d = α d := hinv d (hdu.symm ▸ u.property)
      have h2 : MulAction.orbitRel G D d (α d) :=
        ⟨⟨α', hα'_mem⟩, by change α' (α d) = d; rw [← hdα', hα' d]⟩
      have h3 : MulAction.orbitRel G D (α d) y := ih hdv hy
      exact (MulAction.orbitRel G D).iseqv.trans ((MulAction.orbitRel G D).iseqv.trans h1 h2) h3
  exact hwalk w rfl rfl

end CycleListHelpers

/-! ### 1. Vertex-Star Simple Boundary Cycle Theorem -/

section VertexStarCycle

open Equiv Equiv.Perm TauCeti

namespace PolyhedralMap

variable {D : Type} [Fintype D] (M : PolyhedralMap D)

/-- Moving backward by `faceRot⁻¹` moves along a dart to its opposite endpoint vertex. -/
theorem vertOf_faceRot_inv (d : D) : M.vertOf (M.faceRot⁻¹ d) = M.vertOf (M.inv d) := by
  have hinv : M.inv⁻¹ = M.inv :=
    Equiv.ext fun x ↦ M.inv.injective (by simp [M.inv_inv])
  have h : M.faceRot⁻¹ d = M.rot⁻¹ (M.inv d) := by simp [M.faceRot_def, mul_inv_rev, hinv]
  rw [h, M.vertOf_rot_inv]

/-- Consecutive darts along `faceRot⁻¹` have adjacent vertices in `M.graph`. -/
theorem graph_adj_faceRot_inv (d : D) :
    M.graph.Adj (M.vertOf d) (M.vertOf (M.faceRot⁻¹ d)) := by
  rw [M.vertOf_faceRot_inv]
  exact M.graph_adj_of_dart d

/-- **Vertex-Star Boundary Cycle Theorem**: deleting a vertex `v` from a polyhedral map `M` merges
its incident faces into a single simple cycle `C` in `M.graph - {v}` that visits the cyclic
neighbors `M.vertOf (M.inv ((M.rot ^ j) d₀))` of `v` in exact cyclic order. -/
theorem exists_neighbor_cycle (v : M.Vert) (d₀ : D) (hd₀ : M.vertOf d₀ = v) :
    ∃ (C : List M.Vert) (idx : Fin (M.degree v) → ℕ),
      C.Nodup ∧ 3 ≤ C.length ∧ (∀ u ∈ C, u ≠ v) ∧
      (∀ i : Fin C.length,
        M.graph.Adj C[i]
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      StrictMono idx ∧
      (∀ j : Fin (M.degree v), ∃ hj : idx j < C.length,
        C[idx j]'hj = M.vertOf (M.inv ((M.rot ^ j.val) d₀))) := by
  classical
  let k := M.degree v
  have hk3 : 3 ≤ k := M.three_le_degree v
  have hk_len : (permCycleList M.rot d₀).length = k := by
    dsimp [k]
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e
    simp only [Set.mem_ofPred_eq, ← hd₀, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  let d : ℕ → D := fun j ↦ (M.rot ^ j) d₀
  have hd_v : ∀ j : ℕ, M.vertOf (d j) = v := fun j ↦ by
    rw [← hd₀]; exact M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j, by simp [d]⟩)
  have hd_k : d k = d₀ := by
    dsimp [d]; rw [← hk_len]; exact permCycleList_pow_length M.rot d₀
  have hd_inj : ∀ j₁ < k, ∀ j₂ < k, d j₁ = d j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have hnodup := permCycleList_nodup M.rot d₀
    rw [List.nodup_iff_injective_getElem] at hnodup
    have h1 : j₁ < (permCycleList M.rot d₀).length := by omega
    have h2 : j₂ < (permCycleList M.rot d₀).length := by omega
    have hget : (permCycleList M.rot d₀)[j₁]'h1 = (permCycleList M.rot d₀)[j₂]'h2 := by
      simpa [d] using hEq
    have hfin : (⟨j₁, h1⟩ : Fin (permCycleList M.rot d₀).length) = ⟨j₂, h2⟩ := hnodup hget
    exact congrArg Fin.val hfin
  let dartArc : ℕ → List D := fun j ↦
    ((permCycleList M.faceRot⁻¹ (d j)).tail).dropLast
  let vertArc : ℕ → List M.Vert := fun j ↦ (dartArc j).map M.vertOf
  have hface_len : ∀ j : ℕ,
      (permCycleList M.faceRot⁻¹ (d j)).length = M.faceSize (M.faceOf (d j)) := by
    intro j
    rw [permCycleList_length, M.faceSize_def]
    congr 1; ext e
    simp only [Set.mem_ofPred_eq, M.faceOf_eq_iff, Perm.sameCycle_inv]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have harc_len : ∀ j : ℕ, (dartArc j).length = M.faceSize (M.faceOf (d j)) - 2 := by
    intro j
    simp only [dartArc, List.length_dropLast, List.length_tail, hface_len j]
    omega
  have harc_pos : ∀ j : ℕ, 1 ≤ (dartArc j).length := by
    intro j
    have := M.three_le_faceSize (M.faceOf (d j))
    rw [harc_len j]; omega
  have harc_get : ∀ (j m : ℕ) (hm : m < (dartArc j).length),
      (dartArc j)[m]'hm = (M.faceRot⁻¹ ^ (m + 1)) (d j) := by
    intro j m hm
    have hlt : m + 1 < (permCycleList M.faceRot⁻¹ (d j)).length := by
      have := harc_len j; have := hface_len j; omega
    simp [dartArc, permCycleList, List.getElem_dropLast, List.getElem_tail]
  have harc_face : ∀ (j : ℕ) {e : D}, e ∈ dartArc j → M.faceOf e = M.faceOf (d j) := by
    intro j e he
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
    rw [harc_get j m hm]
    exact M.faceOf_eq_iff.mpr
      (Perm.sameCycle_inv.mp (Perm.SameCycle.symm ⟨(m + 1 : ℕ), by rw [zpow_natCast]⟩))
  have harc_ne_v : ∀ (j : ℕ) {e : D}, e ∈ dartArc j → M.vertOf e ≠ v := by
    intro j e he hEq
    have hf : M.faceOf e = M.faceOf (d j) := harc_face j he
    have hed : e = d j := M.same_vert_same_face_eq (hEq.trans (hd_v j).symm) hf
    obtain ⟨m, hm, hget⟩ := List.getElem_of_mem he
    have hnodup := permCycleList_nodup M.faceRot⁻¹ (d j)
    rw [List.nodup_iff_injective_getElem] at hnodup
    have hlt : m + 1 < (permCycleList M.faceRot⁻¹ (d j)).length := by
      have := harc_len j; have := hface_len j; omega
    have h0 : 0 < (permCycleList M.faceRot⁻¹ (d j)).length := by omega
    have hget0 : (permCycleList M.faceRot⁻¹ (d j))[m + 1]'hlt =
        (permCycleList M.faceRot⁻¹ (d j))[0]'h0 := by
      simp only [permCycleList, List.getElem_map, List.getElem_range]
      rw [← harc_get j m hm, hget, hed, pow_zero, Perm.one_apply]
    have hfin : (⟨m + 1, hlt⟩ : Fin (permCycleList M.faceRot⁻¹ (d j)).length) = ⟨0, h0⟩ :=
      hnodup hget0
    have hval : m + 1 = 0 := congrArg Fin.val hfin
    omega
  have harc_ne_last : ∀ (j : ℕ) {e : D}, e ∈ dartArc j → e ≠ M.faceRot (d j) := by
    intro j e he hEq
    obtain ⟨m, hm, hget⟩ := List.getElem_of_mem he
    let L := M.faceSize (M.faceOf (d j))
    have hL3 : 3 ≤ L := M.three_le_faceSize (M.faceOf (d j))
    have hpowL : (M.faceRot⁻¹ ^ L) (d j) = d j := by
      dsimp [L]; rw [← hface_len j]; exact permCycleList_pow_length M.faceRot⁻¹ (d j)
    have hlast : (M.faceRot⁻¹ ^ (L - 1)) (d j) = M.faceRot (d j) := by
      have h1 : M.faceRot⁻¹ ((M.faceRot⁻¹ ^ (L - 1)) (d j)) = d j := by
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L), hpowL]
      have h2 := congrArg M.faceRot h1
      simpa using h2
    have hnodup := permCycleList_nodup M.faceRot⁻¹ (d j)
    rw [List.nodup_iff_injective_getElem] at hnodup
    have hlt1 : m + 1 < (permCycleList M.faceRot⁻¹ (d j)).length := by
      have := harc_len j; have := hface_len j; omega
    have hlt2 : L - 1 < (permCycleList M.faceRot⁻¹ (d j)).length := by
      rw [hface_len j]; omega
    have hgetEq : (permCycleList M.faceRot⁻¹ (d j))[m + 1]'hlt1 =
        (permCycleList M.faceRot⁻¹ (d j))[L - 1]'hlt2 := by
      simp only [permCycleList, List.getElem_map, List.getElem_range]
      rw [← harc_get j m hm, hget, hEq, hlast]
    have hfin : (⟨m + 1, hlt1⟩ : Fin (permCycleList M.faceRot⁻¹ (d j)).length) = ⟨L - 1, hlt2⟩ :=
      hnodup hgetEq
    have hidx : m + 1 = L - 1 := congrArg Fin.val hfin
    have := harc_len j
    omega
  have hvertArc_nodup : ∀ j : ℕ, (vertArc j).Nodup := by
    intro j
    have hnd : (dartArc j).Nodup :=
      (permCycleList_nodup M.faceRot⁻¹ (d j)).tail.sublist (List.dropLast_sublist _)
    exact hnd.map_on fun x hx y hy hEq ↦
      M.same_vert_same_face_eq hEq ((harc_face j hx).trans (harc_face j hy).symm)
  have hvertArc_disj : ∀ j₁ < k, ∀ j₂ < k, j₁ ≠ j₂ →
      ∀ u, u ∈ vertArc j₁ → u ∉ vertArc j₂ := by
    intro j₁ hj₁ j₂ hj₂ hne u hu₁ hu₂
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hu₁
    obtain ⟨e₂, he₂, hEq_u⟩ := List.mem_map.mp hu₂
    have hf_ne : M.faceOf (d j₁) ≠ M.faceOf (d j₂) := fun hEq ↦
      hne (hd_inj j₁ hj₁ j₂ hj₂
        (M.same_vert_same_face_eq ((hd_v j₁).trans (hd_v j₂).symm) hEq))
    have huv : v ≠ M.vertOf e₁ := (harc_ne_v j₁ he₁).symm
    obtain ⟨x, hxv, hxu, hxf⟩ := M.exists_shared_edge_of_two_common_verts hf_ne huv
      ⟨d j₁, hd_v j₁, rfl⟩ ⟨d j₂, hd_v j₂, rfl⟩
      ⟨e₁, rfl, harc_face j₁ he₁⟩ ⟨e₂, hEq_u, harc_face j₂ he₂⟩
    rcases hxf with ⟨hxf1, hxf2⟩ | ⟨hxf2, hxf1⟩
    · have hxd1 : x = d j₁ := M.same_vert_same_face_eq (hxv.trans (hd_v j₁).symm) hxf1
      subst hxd1
      have hrot_f : M.faceOf (M.rot⁻¹ (d j₁)) = M.faceOf (d j₂) := by
        calc M.faceOf (M.rot⁻¹ (d j₁))
            = M.faceOf (M.faceRot (M.rot⁻¹ (d j₁))) := (M.faceOf_faceRot _).symm
          _ = M.faceOf (M.inv (d j₁)) := by simp [M.faceRot_def]
          _ = M.faceOf (d j₂) := hxf2
      have hrot_eq : M.rot⁻¹ (d j₁) = d j₂ :=
        M.same_vert_same_face_eq ((M.vertOf_rot_inv _).trans ((hd_v j₁).trans (hd_v j₂).symm))
          hrot_f
      have hinv_eq : M.inv (d j₁) = M.faceRot (d j₂) := by
        rw [← hrot_eq]; simp [M.faceRot_def]
      have he2_eq : e₂ = M.faceRot (d j₂) :=
        M.same_vert_same_face_eq
          (hEq_u.trans (hxu.symm.trans (congrArg M.vertOf hinv_eq)))
          ((harc_face j₂ he₂).trans (M.faceOf_faceRot (d j₂)).symm)
      exact harc_ne_last j₂ he₂ he2_eq
    · have hxd2 : x = d j₂ := M.same_vert_same_face_eq (hxv.trans (hd_v j₂).symm) hxf2
      subst hxd2
      have hrot_f : M.faceOf (M.rot⁻¹ (d j₂)) = M.faceOf (d j₁) := by
        calc M.faceOf (M.rot⁻¹ (d j₂))
            = M.faceOf (M.faceRot (M.rot⁻¹ (d j₂))) := (M.faceOf_faceRot _).symm
          _ = M.faceOf (M.inv (d j₂)) := by simp [M.faceRot_def]
          _ = M.faceOf (d j₁) := hxf1
      have hrot_eq : M.rot⁻¹ (d j₂) = d j₁ :=
        M.same_vert_same_face_eq ((M.vertOf_rot_inv _).trans ((hd_v j₂).trans (hd_v j₁).symm))
          hrot_f
      have hinv_eq : M.inv (d j₂) = M.faceRot (d j₁) := by
        rw [← hrot_eq]; simp [M.faceRot_def]
      have he1_eq : e₁ = M.faceRot (d j₁) :=
        M.same_vert_same_face_eq
          (hxu.symm.trans (congrArg M.vertOf hinv_eq))
          ((harc_face j₁ he₁).trans (M.faceOf_faceRot (d j₁)).symm)
      exact harc_ne_last j₁ he₁ he1_eq
  let Dlist : List D := ((List.range k).map dartArc).flatten
  let C : List M.Vert := Dlist.map M.vertOf
  let off : ℕ → ℕ := fun r ↦ ((List.range r).map fun j ↦ (dartArc j).length).sum
  have hoff_step : ∀ r : ℕ, off (r + 1) = off r + (dartArc r).length := by
    intro r
    simp [off, List.range_succ, List.sum_append]
  have hoff_k : off k = Dlist.length := by
    simp only [off, Dlist, List.length_flatten, List.map_map]; rfl
  have hC_len : C.length = Dlist.length := List.length_map _
  have hC_ge3 : 3 ≤ C.length := by
    have hsum : ∀ r : ℕ, r ≤ off r := by
      intro r
      induction r with
      | zero => simp [off]
      | succ r ih => rw [hoff_step]; have := harc_pos r; omega
    have := hsum k
    omega
  have hoff_mono : StrictMono (fun j : Fin k ↦ off j.val) := by
    intro a b hab
    have hlt : ∀ m n : ℕ, m < n → off m < off n := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [hoff_step]
        have := harc_pos n
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt'
        · omega
        · have := ih hlt'; omega
    exact hlt a.val b.val hab
  have hDlist_get : ∀ (j : ℕ) (hj : j < k) (m : ℕ) (hm : m < (dartArc j).length),
      ∃ hi : off j + m < Dlist.length, Dlist[off j + m]'hi = (dartArc j)[m]'hm := by
    intro j hj m hm
    have hsplit :
        List.range k = List.range j ++ [j] ++ (List.range (k - j - 1)).map ((j + 1) + ·) := by
      have h1 :
          List.range k = List.range (j + 1) ++ (List.range (k - (j + 1))).map ((j + 1) + ·) := by
        have hk_eq : k = (j + 1) + (k - (j + 1)) := by omega
        conv_lhs => rw [hk_eq, List.range_add]
      rw [h1, List.range_succ]
      simp [Nat.sub_sub]
    have hD_split : Dlist = ((List.range j).map dartArc).flatten ++ dartArc j ++
        (((List.range (k - j - 1)).map ((j + 1) + ·)).map dartArc).flatten := by
      simp [Dlist, hsplit, List.map_append, List.flatten_append]
    have hpre_len : (((List.range j).map dartArc).flatten).length = off j := by
      simp only [off, List.length_flatten, List.map_map]; rfl
    have hi : off j + m < Dlist.length := by
      rw [hD_split]; simp [hpre_len]; omega
    refine ⟨hi, ?_⟩
    have hi1 : off j + m < ((((List.range j).map dartArc).flatten) ++ dartArc j).length := by
      simp [hpre_len]; omega
    have hget1 : Dlist[off j + m]'hi =
        ((((List.range j).map dartArc).flatten) ++ dartArc j)[off j + m]'hi1 := by
      simp only [hD_split]
      exact List.getElem_append_left hi1
    rw [hget1, List.getElem_append_right
      (by omega : (((List.range j).map dartArc).flatten).length ≤ off j + m)]
    simp [hpre_len]
  have hDlist_decomp : ∀ i < Dlist.length,
      ∃ (j : ℕ) (_ : j < k) (m : ℕ) (_ : m < (dartArc j).length), i = off j + m := by
    intro i hi
    have hex : ∃ r : ℕ, r < k ∧ i < off (r + 1) := by
      refine ⟨k - 1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      rw [this, hoff_k]; exact hi
    let j := Nat.find hex
    have hj_lt : j < k := (Nat.find_spec hex).1
    have hj_hi : i < off (j + 1) := (Nat.find_spec hex).2
    have hj_ge : off j ≤ i := by
      cases hEq : j with
      | zero => simp [off]
      | succ j' =>
        by_contra hlt
        push Not at hlt
        have hlt_find : j' < Nat.find hex := by change j' < j; omega
        exact Nat.find_min hex hlt_find ⟨by omega, hlt⟩
    refine ⟨j, hj_lt, i - off j, ?_, by omega⟩
    rw [hoff_step] at hj_hi
    omega
  have hC_nodup : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
    obtain ⟨j₁, hj₁, m₁, hm₁, rfl⟩ := hDlist_decomp i₁ (hC_len ▸ hi₁)
    obtain ⟨j₂, hj₂, m₂, hm₂, rfl⟩ := hDlist_decomp i₂ (hC_len ▸ hi₂)
    obtain ⟨_, hget₁⟩ := hDlist_get j₁ hj₁ m₁ hm₁
    obtain ⟨_, hget₂⟩ := hDlist_get j₂ hj₂ m₂ hm₂
    have hvEq : M.vertOf ((dartArc j₁)[m₁]'hm₁) = M.vertOf ((dartArc j₂)[m₂]'hm₂) := by
      simpa [C, hget₁, hget₂] using hEq
    have hjEq : j₁ = j₂ := by
      by_contra hne
      have hu1 : M.vertOf ((dartArc j₁)[m₁]'hm₁) ∈ vertArc j₁ :=
        List.mem_map.mpr ⟨_, List.getElem_mem hm₁, rfl⟩
      have hu2 : M.vertOf ((dartArc j₁)[m₁]'hm₁) ∈ vertArc j₂ :=
        List.mem_map.mpr ⟨_, List.getElem_mem hm₂, hvEq.symm⟩
      exact hvertArc_disj j₁ hj₁ j₂ hj₂ hne _ hu1 hu2
    subst hjEq
    have hnd := hvertArc_nodup j₁
    rw [List.nodup_iff_injective_getElem] at hnd
    have hlenV : (vertArc j₁).length = (dartArc j₁).length := List.length_map _
    have hm1V : m₁ < (vertArc j₁).length := by omega
    have hm2V : m₂ < (vertArc j₁).length := by omega
    have hvGet : (vertArc j₁)[m₁]'hm1V = (vertArc j₁)[m₂]'hm2V := by
      simpa [vertArc] using hvEq
    have hfin : (⟨m₁, hm1V⟩ : Fin (vertArc j₁).length) = ⟨m₂, hm2V⟩ := hnd hvGet
    have hmEq : m₁ = m₂ := congrArg Fin.val hfin
    exact Fin.ext (by dsimp only; omega)
  have hC_ne_v : ∀ u ∈ C, u ≠ v := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    exact harc_ne_v j hel
  have harc_last_step : ∀ j : ℕ,
      M.faceRot⁻¹ ((dartArc j)[(dartArc j).length - 1]'(by have := harc_pos j; omega)) =
        M.inv (d (j + 1)) := by
    intro j
    let L := M.faceSize (M.faceOf (d j))
    have hL3 : 3 ≤ L := M.three_le_faceSize (M.faceOf (d j))
    rw [harc_get j _ (by have := harc_pos j; omega)]
    have hlen : (dartArc j).length - 1 + 1 = L - 2 := by
      have := harc_len j; omega
    rw [hlen, ← Perm.mul_apply, ← pow_succ']
    have hsub : L - 2 + 1 = L - 1 := by omega
    rw [hsub]
    have hpowL : (M.faceRot⁻¹ ^ L) (d j) = d j := by
      dsimp [L]; rw [← hface_len j]; exact permCycleList_pow_length M.faceRot⁻¹ (d j)
    have h1 : M.faceRot⁻¹ ((M.faceRot⁻¹ ^ (L - 1)) (d j)) = d j := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L), hpowL]
    have h2 : (M.faceRot⁻¹ ^ (L - 1)) (d j) = M.faceRot (d j) := by
      have := congrArg M.faceRot h1
      simpa using this
    rw [h2]
    simp [M.faceRot_def, d, pow_succ']
  have hC_adj : ∀ i : Fin C.length,
      M.graph.Adj C[i]
        (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro ⟨i, hi⟩
    have hiD : i < Dlist.length := hC_len ▸ hi
    obtain ⟨j, hj, m, hm, rfl⟩ := hDlist_decomp i hiD
    obtain ⟨_, hget1⟩ := hDlist_get j hj m hm
    have hCi : C[off j + m]'hi = M.vertOf ((dartArc j)[m]'hm) := by
      simp [C, hget1]
    change M.graph.Adj (C[off j + m]'hi)
      (C[(off j + m + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
    rw [hCi]
    by_cases hm1 : m + 1 < (dartArc j).length
    · have hmodD : (off j + m + 1) % Dlist.length = off j + (m + 1) := by
        obtain ⟨hi2, _⟩ := hDlist_get j hj (m + 1) hm1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨_, hget2⟩ := hDlist_get j hj (m + 1) hm1
      have hCn : C[(off j + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
          M.vertOf ((dartArc j)[m + 1]'hm1) := by
        simp only [C, List.getElem_map, List.length_map, hmodD, hget2]
      rw [hCn, harc_get j m hm, harc_get j (m + 1) hm1]
      have hstep :
          (M.faceRot⁻¹ ^ (m + 1 + 1)) (d j) = M.faceRot⁻¹ ((M.faceRot⁻¹ ^ (m + 1)) (d j)) := by
        rw [pow_succ', Perm.mul_apply]
      rw [hstep]
      exact M.graph_adj_faceRot_inv _
    · have hm_last : m = (dartArc j).length - 1 := by omega
      have hstep_v : M.vertOf (M.faceRot⁻¹ ((dartArc j)[m]'hm)) =
          M.vertOf (M.inv (d (j + 1))) := by
        have hEq : (dartArc j)[m]'hm =
            (dartArc j)[(dartArc j).length - 1]'(by have := harc_pos j; omega) := by
          congr 1
        rw [hEq, harc_last_step j]
      by_cases hj1 : j + 1 < k
      · have hmod : (off j + m + 1) % C.length = off (j + 1) + 0 := by
          have hoff_eq : off j + m + 1 = off (j + 1) := by
            rw [hoff_step]; omega
          obtain ⟨hi2, _⟩ := hDlist_get (j + 1) hj1 0 (by have := harc_pos (j + 1); omega)
          rw [hoff_eq, add_zero, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨_, hget2⟩ := hDlist_get (j + 1) hj1 0 (by have := harc_pos (j + 1); omega)
        have hCn : C[(off j + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            M.vertOf (M.inv (d (j + 1))) := by
          simp only [C, List.getElem_map, hmod, hget2]
          rw [harc_get (j + 1) 0 (by have := harc_pos (j + 1); omega), pow_one,
            M.vertOf_faceRot_inv]
        rw [hCn, ← hstep_v]
        exact M.graph_adj_faceRot_inv _
      · have hj_last : j + 1 = k := by omega
        have hmod : (off j + m + 1) % C.length = off 0 + 0 := by
          have hoff_eq : off j + m + 1 = C.length := by
            rw [hC_len, ← hoff_k, ← hj_last, hoff_step]; omega
          simp [hoff_eq, off]
        obtain ⟨_, hget2⟩ := hDlist_get 0 (by omega) 0 (by have := harc_pos 0; omega)
        have hCn : C[(off j + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            M.vertOf (M.inv (d (j + 1))) := by
          simp only [C, List.getElem_map, hmod, hget2]
          rw [harc_get 0 0 (by have := harc_pos 0; omega), pow_one, M.vertOf_faceRot_inv, hj_last,
            hd_k]
          rfl
        rw [hCn, ← hstep_v]
        exact M.graph_adj_faceRot_inv _
  refine ⟨C, fun j ↦ off j.val, hC_nodup, hC_ge3, hC_ne_v, hC_adj, hoff_mono, ?_⟩
  intro j
  obtain ⟨hi, hget⟩ := hDlist_get j.val j.isLt 0 (by have := harc_pos j.val; omega)
  refine ⟨by rw [hC_len]; simpa using hi, ?_⟩
  have h0 : off j.val + 0 = off j.val := add_zero _
  simp only [C, List.getElem_map]
  have hget' :
      Dlist[off j.val]'(by simpa using hi) =
        (dartArc j.val)[0]'(by have := harc_pos j.val; omega) := by
    simpa [h0] using hget
  rw [hget', harc_get j.val 0 (by have := harc_pos j.val; omega), pow_one, M.vertOf_faceRot_inv]

/-! ### 2. Degree-3 Facial Triangle Characterization -/

/-- **Degree-3 Triangle Lemma**: at a degree-$3$ vertex `v` with cyclic darts `d₀`, `d₁ = rot d₀`,
`d₂ = rot d₁`, if `vertOf (inv d₀)` and `vertOf (inv d₁)` are adjacent via `e`, then `faceOf d₀`
is a triangular face with `faceRot⁻¹ d₀ = e` and `faceSize (faceOf d₀) = 3`. -/
theorem degree_three_adj_face_triangle {v : M.Vert} (hdeg : M.degree v = 3)
    {d₀ e : D} (hd₀ : M.vertOf d₀ = v)
    (he0 : M.vertOf e = M.vertOf (M.inv d₀))
    (he1 : M.vertOf (M.inv e) = M.vertOf (M.inv (M.rot d₀))) :
    M.faceRot⁻¹ d₀ = e ∧ M.faceSize (M.faceOf d₀) = 3 := by
  classical
  have : Nonempty D := M.nonempty_dart
  let d₁ := M.rot d₀
  let d₂ := M.rot d₁
  let w₀ := M.vertOf (M.inv d₀)
  let w₁ := M.vertOf (M.inv d₁)
  let w₂ := M.vertOf (M.inv d₂)
  have hd₁ : M.vertOf d₁ = v := (M.vertOf_rot d₀).trans hd₀
  have hd₂ : M.vertOf d₂ = v := (M.vertOf_rot d₁).trans hd₁
  have hlen3 : (permCycleList M.rot d₀).length = 3 := by
    rw [permCycleList_length, ← hdeg, degree]
    congr 1; ext z
    simp only [Set.mem_ofPred_eq, ← hd₀, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hd₃ : M.rot d₂ = d₀ := by
    have hpow := permCycleList_pow_length M.rot d₀
    rw [hlen3] at hpow
    simpa [d₂, d₁, pow_succ'] using hpow
  have hd01 : d₀ ≠ d₁ := (M.rot_ne_self d₀).symm
  have hd12 : d₁ ≠ d₂ := (M.rot_ne_self d₁).symm
  have hd02 : d₀ ≠ d₂ := fun hEq ↦ hd01 (by
    have := congrArg M.rot hEq; rw [hd₃] at this; exact this.symm)
  have hv_darts : ∀ z : D, M.vertOf z = v → z = d₀ ∨ z = d₁ ∨ z = d₂ := by
    intro z hz
    have hmem : z ∈ permCycleList M.rot d₀ :=
      (mem_permCycleList_iff M.rot d₀ z).mpr (M.vertOf_eq_iff.mp (hd₀.trans hz.symm))
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hi
    have hi3 : i < 3 := by
      have := hlen3; simp only [permCycleList_length] at this; omega
    interval_cases i
    · left; rfl
    · right; left; rfl
    · right; right; simp [d₂, d₁, pow_succ']
  have hw0_ne_v : w₀ ≠ v := hd₀ ▸ M.vertOf_inv_ne d₀
  have hw1_ne_v : w₁ ≠ v := hd₁ ▸ M.vertOf_inv_ne d₁
  have hw2_ne_v : w₂ ≠ v := hd₂ ▸ M.vertOf_inv_ne d₂
  have hw01 : w₀ ≠ w₁ := fun hEq ↦ hd01
    (M.no_parallel d₀ d₁ (M.vertOf_eq_iff.mp (hd₀.trans hd₁.symm)) (M.vertOf_eq_iff.mp hEq))
  have hw02 : w₀ ≠ w₂ := fun hEq ↦ hd02
    (M.no_parallel d₀ d₂ (M.vertOf_eq_iff.mp (hd₀.trans hd₂.symm)) (M.vertOf_eq_iff.mp hEq))
  have hw12 : w₁ ≠ w₂ := fun hEq ↦ hd12
    (M.no_parallel d₁ d₂ (M.vertOf_eq_iff.mp (hd₁.trans hd₂.symm)) (M.vertOf_eq_iff.mp hEq))
  -- Perform the 3 contractions: d₀, d₁, e
  let ρ₁ : Perm D := contractRot M.rot M.inv d₀
  let α₁ : Perm D := deleteInvolution M.inv d₀
  have hα₁_inv : Function.Involutive α₁ := involutive_deleteInvolution M.inv_involutive d₀
  have hχ₁ : dartEulerChar ρ₁ α₁ = 2 := by
    rw [dartEulerChar_contract_of_not_sameCycle M.inv_involutive (M.no_loops d₀),
      M.eulerChar_eq_two]
  have hd1_ne_d0 : d₁ ≠ d₀ := hd01.symm
  have hd1_ne_id0 : d₁ ≠ M.inv d₀ := fun hEq ↦ hw0_ne_v (by dsimp [w₀]; rw [← hEq, hd₁])
  have hα₁_d1 : α₁ d₁ = M.inv d₁ :=
    deleteInvolution_apply_of_ne M.inv_involutive hd1_ne_d0 hd1_ne_id0
  have hnot_sc1 : ¬ ρ₁.SameCycle d₁ (α₁ d₁) := by
    rw [hα₁_d1]
    intro hsc
    have hnot_v : ¬ M.rot.SameCycle (M.inv d₁) d₀ := fun h ↦
      hw1_ne_v ((M.vertOf_eq_iff.mpr h).trans hd₀)
    have hnot_w0 : ¬ M.rot.SameCycle (M.inv d₁) (M.inv d₀) := fun h ↦
      hw01 (M.vertOf_eq_iff.mpr h).symm
    have hsc_rev : ρ₁.SameCycle (M.inv d₁) d₁ := hsc.symm
    -- Show every dart in ρ₁-cycle of inv d₁ stays in M.rot-cycle of inv d₁!
    have hstay : ∀ k : ℕ, M.rot.SameCycle (M.inv d₁) ((ρ₁ ^ k) (M.inv d₁)) := by
      intro k
      induction k with
      | zero => exact .rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        have hrot_sc : M.rot.SameCycle (M.inv d₁) (M.rot ((ρ₁ ^ k) (M.inv d₁))) :=
          ih.trans ⟨1, rfl⟩
        have hnea : M.rot ((ρ₁ ^ k) (M.inv d₁)) ≠ d₀ :=
          fun hEq ↦ hnot_v (hEq ▸ hrot_sc)
        have hneb : M.rot ((ρ₁ ^ k) (M.inv d₁)) ≠ M.inv d₀ :=
          fun hEq ↦ hnot_w0 (hEq ▸ hrot_sc)
        have hstep : ρ₁ ((ρ₁ ^ k) (M.inv d₁)) = M.rot ((ρ₁ ^ k) (M.inv d₁)) := by
          change contractRot M.rot M.inv d₀ ((ρ₁ ^ k) (M.inv d₁)) = M.rot ((ρ₁ ^ k) (M.inv d₁))
          rw [contractRot_def, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
        rwa [hstep]
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc_rev
    have hsc_d1 : M.rot.SameCycle (M.inv d₁) d₁ := by
      conv_rhs => rw [← hk]
      exact hstay k
    exact hw1_ne_v ((M.vertOf_eq_iff.mpr hsc_d1).trans hd₁)
  let ρ₂ : Perm D := contractRot ρ₁ α₁ d₁
  let α₂ : Perm D := deleteInvolution α₁ d₁
  have hα₂_inv : Function.Involutive α₂ := involutive_deleteInvolution hα₁_inv d₁
  have hχ₂ : dartEulerChar ρ₂ α₂ = 2 := by
    rw [dartEulerChar_contract_of_not_sameCycle hα₁_inv hnot_sc1, hχ₁]
  -- Check e is active in α₂ and is a loop in ρ₂
  have he_ne_d0 : e ≠ d₀ := fun hEq ↦ hw0_ne_v (he0.symm.trans (hEq ▸ hd₀))
  have he_ne_id0 : e ≠ M.inv d₀ := fun hEq ↦
    hw1_ne_v (he1.symm.trans (by rw [hEq, M.inv_inv, hd₀]))
  have he_ne_d1 : e ≠ d₁ := fun hEq ↦ hw0_ne_v (he0.symm.trans (hEq ▸ hd₁))
  have he_ne_id1 : e ≠ M.inv d₁ := fun hEq ↦ hw01 (he0.symm.trans (by rw [hEq]))
  have hα₁_e : α₁ e = M.inv e :=
    deleteInvolution_apply_of_ne M.inv_involutive he_ne_d0 he_ne_id0
  have hα₂_e : α₂ e = M.inv e := by
    rw [deleteInvolution_apply_of_ne hα₁_inv he_ne_d1 (hα₁_d1 ▸ he_ne_id1), hα₁_e]
  have hα₂_ne : α₂ e ≠ e := hα₂_e ▸ M.inv_ne_self e
  have hsc_e_ρ2 : ρ₂.SameCycle e (α₂ e) := by
    rw [hα₂_e]
    have hsc1 : ρ₁.SameCycle e d₁ := by
      have : ρ₁ = Equiv.swap d₀ (M.inv d₀) * M.rot := contractRot_def _ _ _
      rw [this]
      exact (sameCycle_swap_mul_of_not_sameCycle (M.no_loops d₀)
        (M.vertOf_eq_iff.mp (hd₁.trans hd₀.symm))
        (M.vertOf_eq_iff.mp he0)).symm
    have hsc2 : ρ₂.SameCycle e (M.inv e) := by
      have hρ2_def : ρ₂ = Equiv.swap d₁ (M.inv d₁) * ρ₁ := by
        simp [ρ₂, contractRot_def, hα₁_d1]
      rw [hρ2_def]
      have hsc_ie : ρ₁.SameCycle (M.inv e) (M.inv d₁) := by
        have hnot_v : ¬ M.rot.SameCycle (M.inv e) d₀ := fun h ↦
          hw1_ne_v (he1.symm.trans ((M.vertOf_eq_iff.mpr h).trans hd₀))
        have hnot_w0 : ¬ M.rot.SameCycle (M.inv e) (M.inv d₀) := fun h ↦
          hw01 (he1.symm.trans (M.vertOf_eq_iff.mpr h)).symm
        have hsc_rot : M.rot.SameCycle (M.inv e) (M.inv d₁) := M.vertOf_eq_iff.mp he1
        obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc_rot
        refine sameCycle_iff_exists_nat_pow.mpr ⟨k, ?_⟩
        have hpow : ∀ m ≤ k, (ρ₁ ^ m) (M.inv e) = (M.rot ^ m) (M.inv e) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply, ih (Nat.le_of_lt hm), pow_succ', Perm.mul_apply]
            have hrot_sc : M.rot.SameCycle (M.inv e) (M.rot ((M.rot ^ m) (M.inv e))) :=
              ⟨(m + 1 : ℕ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
            have hnea : M.rot ((M.rot ^ m) (M.inv e)) ≠ d₀ :=
              fun hEq ↦ hnot_v (hEq ▸ hrot_sc)
            have hneb : M.rot ((M.rot ^ m) (M.inv e)) ≠ M.inv d₀ := fun hEq ↦
              hnot_w0 (hEq ▸ hrot_sc)
            simp [ρ₁, contractRot_def, Equiv.swap_apply_of_ne_of_ne hnea hneb]
        exact (hpow k le_rfl).trans hk
      exact sameCycle_swap_mul_of_not_sameCycle (hα₁_d1 ▸ hnot_sc1) hsc1 hsc_ie
    exact hsc2
  let ρ₃ : Perm D := contractRot ρ₂ α₂ e
  let α₃ : Perm D := deleteInvolution α₂ e
  have hα₃_inv : Function.Involutive α₃ := involutive_deleteInvolution hα₂_inv e
  have hχ₃ : dartEulerChar ρ₃ α₃ = 4 := by
    rw [dartEulerChar_contract_of_sameCycle hα₂_inv hα₂_ne hsc_e_ρ2, hχ₂]
    norm_num
  have hface_pres : α₃ * ρ₃ = M.faceRot := by
    calc α₃ * ρ₃ = α₂ * ρ₂ := deleteInvolution_mul_contractRot hα₂_inv ρ₂ e
      _ = α₁ * ρ₁ := deleteInvolution_mul_contractRot hα₁_inv ρ₁ d₁
      _ = M.inv * M.rot := deleteInvolution_mul_contractRot M.inv_involutive M.rot d₀
      _ = M.faceRot := rfl
  -- Show M.graph - {v, w₀, w₁} is preconnected (since v is a leaf of M.graph - {w₀, w₁})!
  let S : Set M.Vert := {v, w₀, w₁}
  have hpre_S : (M.graph.induce Sᶜ).Preconnected := by
    let S₂ : Set M.Vert := {w₀, w₁}
    have hpre₂ : (M.graph.induce S₂ᶜ).Preconnected := by
      apply (isVertexConnected_iff.mp M.vertexConnected_three).2
      have hle : S₂.encard ≤ 2 := by
        calc S₂.encard ≤ ({w₁} : Set M.Vert).encard + 1 := Set.encard_insert_le {w₁} w₀
          _ = 2 := by rw [Set.encard_singleton]; rfl
      exact lt_of_le_of_lt hle (by decide)
    -- Every neighbor of v in M.graph outside S₂ is w₂!
    have hv_leaf : ∀ u : M.Vert, u ∈ S₂ᶜ → M.graph.Adj v u → u = w₂ := by
      intro u hu hadj
      obtain ⟨_, z, hzv, hzu⟩ := M.graph_adj_iff.mp hadj
      rcases hv_darts z hzv with rfl | rfl | rfl
      · exact absurd (by simp [S₂, ← hzu, w₀]) hu
      · exact absurd (by simp [S₂, ← hzu, w₁]) hu
      · exact hzu.symm
    intro a b
    have ha₂ : a.val ∈ S₂ᶜ := fun h ↦ a.property <| by
      simp only [S, S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto
    have hb₂ : b.val ∈ S₂ᶜ := fun h ↦ b.property <| by
      simp only [S, S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto
    obtain ⟨p⟩ := hpre₂ ⟨a.val, ha₂⟩ ⟨b.val, hb₂⟩
    -- Take a simple path in M.graph - S₂; since v has degree 1 in M.graph - S₂ and
    -- a.val ≠ v, b.val ≠ v, v cannot appear as an internal vertex!
    let q := p.toPath
    have hnot_v : ∀ x ∈ q.val.support, x.val ≠ v := by
      intro x hx hxv
      have hstart : x ≠ ⟨a.val, ha₂⟩ := fun h ↦ a.property (by
        have hav : a.val = v := (congrArg Subtype.val h).symm.trans hxv
        simp [S, hav])
      have hend : x ≠ ⟨b.val, hb₂⟩ := fun h ↦ b.property (by
        have hbv : b.val = v := (congrArg Subtype.val h).symm.trans hxv
        simp [S, hbv])
      -- In a simple path, any internal vertex has ≥ 2 distinct neighbors on the path!
      have hidx := List.getElem_of_mem hx
      obtain ⟨i, hi, hiEq⟩ := hidx
      have hi_pos : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        subst this
        have hhead : q.val.support[0]'hi = ⟨a.val, ha₂⟩ := by simp
        exact hstart (hiEq.symm.trans hhead)
      have hi_lt : i + 1 < q.val.support.length := by
        by_contra hge
        have hlast : i = q.val.support.length - 1 := by omega
        have hget : q.val.support[i]'hi = ⟨b.val, hb₂⟩ := by
          simp [hlast]
        exact hend (hiEq.symm.trans hget)
      have hchain : q.val.support.IsChain (M.graph.induce S₂ᶜ).Adj :=
        Walk.isChain_adj_support q.val
      rw [List.isChain_iff_getElem] at hchain
      have hi_prev : i - 1 < q.val.support.length := by omega
      have hadj1 :
          (M.graph.induce S₂ᶜ).Adj (q.val.support[i - 1]'hi_prev) (q.val.support[i]'hi) := by
        have := hchain (i - 1) (by omega)
        have hadd : i - 1 + 1 = i := by omega
        simpa [hadd] using this
      have hadj2 :
          (M.graph.induce S₂ᶜ).Adj (q.val.support[i]'hi) (q.val.support[i + 1]'hi_lt) :=
        hchain i hi_lt
      have hu1 : (q.val.support[i - 1]'hi_prev).val = w₂ :=
        hv_leaf _ (q.val.support[i - 1]'hi_prev).property
          (by rw [← hxv, ← hiEq]; exact hadj1.symm)
      have hu2 : (q.val.support[i + 1]'hi_lt).val = w₂ :=
        hv_leaf _ (q.val.support[i + 1]'hi_lt).property
          (by rw [← hxv, ← hiEq]; exact hadj2)
      have hsubEq : q.val.support[i - 1]'hi_prev = q.val.support[i + 1]'hi_lt :=
        Subtype.ext (hu1.trans hu2.symm)
      have hnd := q.property.support_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have hfin : (⟨i - 1, hi_prev⟩ : Fin q.val.support.length) = ⟨i + 1, hi_lt⟩ := hnd hsubEq
      have hval : i - 1 = i + 1 := congrArg Fin.val hfin
      omega
    -- Lift q.val to a walk in M.graph.induce Sᶜ!
    have hlift :
        ∀ {u u' : {x : M.Vert // x ∈ S₂ᶜ}} (r : (M.graph.induce S₂ᶜ).Walk u u'),
          (∀ x ∈ r.support, x.val ≠ v) →
            (hu : u.val ∈ Sᶜ) → (hu' : u'.val ∈ Sᶜ) →
              (M.graph.induce Sᶜ).Reachable ⟨u.val, hu⟩ ⟨u'.val, hu'⟩ := by
      intro u u' r
      induction r with
      | nil => intro _ _ _; rfl
      | @cons u x u' hadj r' ih =>
        intro hall hu hu'
        have hxS : x.val ∈ Sᶜ := by
          intro hxmem
          have hxv : x.val ≠ v := hall x (by simp)
          simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
          rcases hxmem with h | h | h
          · exact hxv h
          · exact x.property (by simp [S₂, h])
          · exact x.property (by simp [S₂, h])
        have hstep : (M.graph.induce Sᶜ).Adj ⟨u.val, hu⟩ ⟨x.val, hxS⟩ := hadj
        exact hstep.reachable.trans (ih (fun y hy ↦ hall y (by simp [hy])) hxS hu')
    exact hlift q.val hnot_v a.property b.property
  -- Check ρ₃ and α₃ agree with M.rot and M.inv outside S, and α₃ z = M.inv z for z ∉ T6
  let T6 : Set D := {d₀, M.inv d₀, d₁, M.inv d₁, e, M.inv e}
  have hT6_in_S : ∀ z ∈ T6, M.vertOf z ∈ S ∧ M.vertOf (M.inv z) ∈ S := by
    intro z hz
    simp only [T6, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] <;>
      simp [S, hd₀, hd₁, he0, he1, w₀, w₁, d₁]
  have hα₃_out : ∀ z : D, z ∉ T6 → α₃ z = M.inv z := by
    intro z hz
    have h1 : z ≠ d₀ := fun h ↦ hz (by simp [T6, h])
    have h2 : z ≠ M.inv d₀ := fun h ↦ hz (by simp [T6, h])
    have h3 : z ≠ d₁ := fun h ↦ hz (by simp [T6, h])
    have h4 : z ≠ M.inv d₁ := fun h ↦ hz (by simp [T6, h])
    have h5 : z ≠ e := fun h ↦ hz (by simp [T6, h])
    have h6 : z ≠ M.inv e := fun h ↦ hz (by simp [T6, h])
    rw [deleteInvolution_apply_of_ne hα₂_inv h5 (hα₂_e ▸ h6),
      deleteInvolution_apply_of_ne hα₁_inv h3 (hα₁_d1 ▸ h4),
      deleteInvolution_apply_of_ne M.inv_involutive h1 h2]
  have hα₃_in : ∀ z ∈ T6, α₃ z = z := by
    intro z hz
    simp only [T6, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h]
    · have hne_d0_ie : d₀ ≠ α₂ e := by
        rw [hα₂_e]; intro hEq; exact hw1_ne_v (he1.symm.trans (hEq ▸ hd₀))
      have hne_d0_id1 : d₀ ≠ α₁ d₁ := by
        rw [hα₁_d1]; intro hEq; exact hw1_ne_v (by dsimp [w₁]; rw [← hEq, hd₀])
      rw [deleteInvolution_apply_of_ne hα₂_inv he_ne_d0.symm hne_d0_ie,
        deleteInvolution_apply_of_ne hα₁_inv hd01 hne_d0_id1,
        deleteInvolution_apply_self]
    · have hne1 : M.inv d₀ ≠ e := he_ne_id0.symm
      have hne2 : M.inv d₀ ≠ α₂ e := by
        rw [hα₂_e]; intro hEq; exact hw01 (by dsimp [w₀, w₁, d₁]; rw [← he1, ← hEq])
      have hne3 : M.inv d₀ ≠ d₁ := hd1_ne_id0.symm
      have hne4 : M.inv d₀ ≠ α₁ d₁ := by
        rw [hα₁_d1]; intro hEq; exact hw01 (congrArg M.vertOf hEq)
      rw [deleteInvolution_apply_of_ne hα₂_inv hne1 hne2,
        deleteInvolution_apply_of_ne hα₁_inv hne3 hne4,
        deleteInvolution_apply_partner M.inv_involutive]
    · have hne1 : d₁ ≠ e := he_ne_d1.symm
      have hne2 : d₁ ≠ α₂ e := by
        rw [hα₂_e]; intro hEq; exact hw1_ne_v (he1.symm.trans (hEq ▸ hd₁))
      rw [deleteInvolution_apply_of_ne hα₂_inv hne1 hne2, deleteInvolution_apply_self]
    · have hne1 : M.inv d₁ ≠ e := he_ne_id1.symm
      have hne2 : M.inv d₁ ≠ α₂ e := by
        rw [hα₂_e]; intro hEq; exact hw0_ne_v (he0.symm.trans (by
          have := M.inv.injective hEq; rw [← this, hd₁]))
      rw [deleteInvolution_apply_of_ne hα₂_inv hne1 hne2, ← hα₁_d1,
        deleteInvolution_apply_partner hα₁_inv]
    · exact deleteInvolution_apply_self α₂ e
    · rw [← hα₂_e]; exact deleteInvolution_apply_partner hα₂_inv e
  have hrot_out : ∀ z : D, M.vertOf z ∉ S → ρ₃ z = M.rot z := by
    intro z hz
    have hrot_notS : M.vertOf (M.rot z) ∉ S := by rwa [M.vertOf_rot]
    have hnotT6 : M.rot z ∉ T6 := fun hmem ↦ hrot_notS (hT6_in_S _ hmem).1
    have h1 : M.rot z ≠ d₀ := fun h ↦ hnotT6 (by simp [T6, h])
    have h2 : M.rot z ≠ M.inv d₀ := fun h ↦ hnotT6 (by simp [T6, h])
    have h3 : M.rot z ≠ d₁ := fun h ↦ hnotT6 (by simp [T6, h])
    have h4 : M.rot z ≠ M.inv d₁ := fun h ↦ hnotT6 (by simp [T6, h])
    have h5 : M.rot z ≠ e := fun h ↦ hnotT6 (by simp [T6, h])
    have h6 : M.rot z ≠ M.inv e := fun h ↦ hnotT6 (by simp [T6, h])
    have hρ1 : ρ₁ z = M.rot z := by
      simp [ρ₁, contractRot_def, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hρ2 : ρ₂ z = M.rot z := by
      simp [ρ₂, contractRot_def, hρ1, hα₁_d1, Equiv.swap_apply_of_ne_of_ne h3 h4]
    simp [ρ₃, contractRot_def, hρ2, hα₂_e, Equiv.swap_apply_of_ne_of_ne h5 h6]
  have hinv_out : ∀ z : D, M.vertOf z ∉ S → α₃ z = M.inv z := fun z hz ↦
    hα₃_out z fun hmem ↦ hz (hT6_in_S z hmem).1
  -- Since dartEulerChar ρ₃ α₃ = 4 > 2, G₃ = ⟨ρ₃, α₃⟩ is NOT pretransitive!
  let G₃ : Subgroup (Perm D) := Subgroup.closure ({ρ₃, α₃} : Set (Perm D))
  have hρ₃_mem : ρ₃ ∈ G₃ := Subgroup.subset_closure (by simp)
  have hα₃_mem : α₃ ∈ G₃ := Subgroup.subset_closure (by simp)
  have hnot_pre : ¬ MulAction.IsPretransitive G₃ D :=
    not_isPretransitive_of_two_lt_dartEulerChar (by omega : 2 < dartEulerChar ρ₃ α₃)
  have hz₀_out : M.vertOf (M.inv d₂) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not
    exact ⟨hw2_ne_v, hw02.symm, hw12.symm⟩
  have ⟨x₀, hx₀⟩ : ∃ x₀ : D, ¬ MulAction.orbitRel G₃ D x₀ (M.inv d₂) := by
    by_contra hall
    push Not at hall
    apply hnot_pre
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨g, hg⟩ := (MulAction.orbitRel G₃ D).iseqv.trans
      (hall a) ((MulAction.orbitRel G₃ D).iseqv.symm (hall b))
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  -- Every dart z in the G₃-orbit of x₀ must lie in T6!
  have hinT6 : ∀ z : D, MulAction.orbitRel G₃ D x₀ z → z ∈ T6 := by
    intro z hz
    have hzS : M.vertOf z ∈ S := by
      by_contra hout
      exact hx₀ ((MulAction.orbitRel G₃ D).iseqv.trans hz
        (sameOrbit_closure_of_induce_preconnected_both M.inv_involutive hα₃_inv hpre_S
          hrot_out hinv_out hout hz₀_out))
    by_contra hnotT6
    have hαz : α₃ z = M.inv z := hα₃_out z hnotT6
    have hz_inv_S : M.vertOf (M.inv z) ∈ S := by
      have horb : MulAction.orbitRel G₃ D x₀ (M.inv z) :=
        (MulAction.orbitRel G₃ D).iseqv.trans hz
          ⟨⟨α₃, hα₃_mem⟩, by change α₃ (M.inv z) = z; rw [← hαz, hα₃_inv z]⟩
      by_contra hout
      exact hx₀ ((MulAction.orbitRel G₃ D).iseqv.trans horb
        (sameOrbit_closure_of_induce_preconnected_both M.inv_involutive hα₃_inv hpre_S
          hrot_out hinv_out hout hz₀_out))
    -- Yet every dart with both endpoints in S = {v, w₀, w₁} belongs to T6!
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS hz_inv_S
    have hEq_T6 : z ∈ T6 := by
      rcases hzS with h1 | h1 | h1 <;> rcases hz_inv_S with h2 | h2 | h2
      · exact absurd (h2.trans h1.symm) (M.vertOf_inv_ne z)
      · have := M.no_parallel z d₀ (M.vertOf_eq_iff.mp (h1.trans hd₀.symm))
          (M.vertOf_eq_iff.mp h2)
        simp [T6, this]
      · have := M.no_parallel z d₁ (M.vertOf_eq_iff.mp (h1.trans hd₁.symm))
          (M.vertOf_eq_iff.mp h2)
        simp [T6, this]
      · have := M.no_parallel z (M.inv d₀) (M.vertOf_eq_iff.mp h1)
          (M.vertOf_eq_iff.mp (by rw [M.inv_inv, h2, ← hd₀]))
        simp [T6, this]
      · exact absurd (h2.trans h1.symm) (M.vertOf_inv_ne z)
      · have := M.no_parallel z e (M.vertOf_eq_iff.mp (h1.trans he0.symm))
          (M.vertOf_eq_iff.mp (h2.trans he1.symm))
        simp [T6, this]
      · have := M.no_parallel z (M.inv d₁) (M.vertOf_eq_iff.mp h1)
          (M.vertOf_eq_iff.mp (by rw [M.inv_inv, h2, ← hd₁]))
        simp [T6, this]
      · have := M.no_parallel z (M.inv e) (M.vertOf_eq_iff.mp (h1.trans he1.symm))
          (M.vertOf_eq_iff.mp (by rw [M.inv_inv, h2]; dsimp [w₀]; exact he0.symm))
        simp [T6, this]
      · exact absurd (h2.trans h1.symm) (M.vertOf_inv_ne z)
    exact hnotT6 hEq_T6
  -- Thus the entire face M.faceOf x₀ is contained in T6!
  have hface_in_T6 : ∀ z : D, M.faceOf z = M.faceOf x₀ → z ∈ T6 := by
    intro z hz
    have hsc : M.faceRot.SameCycle x₀ z := (M.faceOf_eq_iff.mp hz).symm
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hpow : ∀ m : ℕ, MulAction.orbitRel G₃ D x₀ ((M.faceRot ^ m) x₀) := by
      intro m
      induction m with
      | zero => exact (MulAction.orbitRel G₃ D).iseqv.refl x₀
      | succ m ih =>
        have hstep : (M.faceRot ^ (m + 1)) x₀ = α₃ (ρ₃ ((M.faceRot ^ m) x₀)) := by
          rw [pow_succ', Perm.mul_apply]
          exact congrFun (congrArg DFunLike.coe hface_pres.symm) ((M.faceRot ^ m) x₀)
        rw [hstep]
        have horb1 : MulAction.orbitRel G₃ D x₀ (ρ₃ ((M.faceRot ^ m) x₀)) :=
          (MulAction.orbitRel G₃ D).iseqv.trans ih
            ⟨⟨ρ₃⁻¹, inv_mem hρ₃_mem⟩, by change ρ₃⁻¹ (ρ₃ _) = _; simp⟩
        have hmem1 : ρ₃ ((M.faceRot ^ m) x₀) ∈ T6 := hinT6 _ horb1
        rw [hα₃_in _ hmem1]
        exact horb1
    exact hinT6 _ (hpow n)
  -- Since faceSize ≥ 3 and a face cannot contain both z and inv z, faceOf x₀ has size 3
  -- and hits each pair {d₀, inv d₀}, {d₁, inv d₁}, {e, inv e} exactly once!
  have hno_both :
      ∀ a : D, ¬ (M.faceOf a = M.faceOf x₀ ∧ M.faceOf (M.inv a) = M.faceOf x₀) := by
    intro a ⟨h1, h2⟩
    exact M.dual_no_loops a (M.faceOf_eq_iff.mp (h1.trans h2.symm))
  have hnot_id0 : M.faceOf (M.inv d₀) ≠ M.faceOf x₀ := by
    intro hEq
    have hd2_f : M.faceOf d₂ = M.faceOf x₀ := by
      calc M.faceOf d₂ = M.faceOf (M.faceRot d₂) := (M.faceOf_faceRot d₂).symm
        _ = M.faceOf (M.inv d₀) := by simp [M.faceRot_def, hd₃]
        _ = M.faceOf x₀ := hEq
    have hd2_T6 : d₂ ∈ T6 := hface_in_T6 d₂ hd2_f
    exact hz₀_out (hT6_in_S d₂ hd2_T6).2
  -- Helper: if S contains no {z, inv z} pair and every z ∈ S has z ∈ P or inv z ∈ P, |S| ≤ |P|
  have hcard_le_pairs : ∀ (S P : Finset D),
      (∀ z ∈ S, z ∈ P ∨ M.inv z ∈ P) → (∀ z ∈ S, M.inv z ∉ S) → S.card ≤ P.card := by
    intro S P hcov hdisj
    let g : D → D := fun z ↦ if z ∈ P then z else M.inv z
    have hmem : ∀ z ∈ S, g z ∈ P := fun z hz ↦ by
      dsimp only [g]
      split_ifs with h
      · exact h
      · exact (hcov z hz).resolve_left h
    have hinj : Set.InjOn g (S : Set D) := fun a ha b hb hEq ↦ by
      dsimp only [g] at hEq
      split_ifs at hEq with haP hbP
      · exact hEq
      · exact absurd (hEq ▸ ha) (hdisj b hb)
      · exact absurd (hEq.symm ▸ hb) (hdisj a ha)
      · exact M.inv.injective hEq
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
  -- Show faceOf d₀ = faceOf x₀; otherwise Fset is covered by {d₁, e} so faceSize ≤ 2
  have hd0_in : M.faceOf d₀ = M.faceOf x₀ := by
    by_contra hnot_d0
    have hle2 : M.faceSize (M.faceOf x₀) ≤ 2 := by
      let Fset : Finset D := Finset.univ.filter fun z : D ↦ M.faceOf z = M.faceOf x₀
      have hcard : Fset.card = M.faceSize (M.faceOf x₀) := by
        rw [M.faceSize_def, ← Set.ncard_coe_finset]
        congr 1; ext z; simp [Fset]
      have hcov : ∀ z ∈ Fset, z ∈ ({d₁, e} : Finset D) ∨ M.inv z ∈ ({d₁, e} : Finset D) := by
        intro z hz
        have hF := (Finset.mem_filter.mp hz).2
        have hT := hface_in_T6 z hF
        simp only [T6, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hF hnot_d0
        · exact absurd hF hnot_id0
        · exact Or.inl (by simp)
        · exact Or.inr (by simp [M.inv_inv])
        · exact Or.inl (by simp)
        · exact Or.inr (by simp [M.inv_inv])
      have hdisj : ∀ z ∈ Fset, M.inv z ∉ Fset := fun z hz hiz ↦
        hno_both z ⟨(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hiz).2⟩
      have hle := hcard_le_pairs Fset {d₁, e} hcov hdisj
      have h2 : ({d₁, e} : Finset D).card ≤ 2 := Finset.card_le_two
      omega
    have hge3 := M.three_le_faceSize (M.faceOf x₀)
    omega
  -- Now faceOf d₀ = faceOf x₀, so Fset is covered by {d₀, d₁, e} and faceSize ≤ 3
  have hle3 : M.faceSize (M.faceOf d₀) ≤ 3 := by
    let Fset : Finset D := Finset.univ.filter fun z : D ↦ M.faceOf z = M.faceOf d₀
    have hcard : Fset.card = M.faceSize (M.faceOf d₀) := by
      rw [M.faceSize_def, ← Set.ncard_coe_finset]
      congr 1; ext z; simp [Fset]
    have hcov :
        ∀ z ∈ Fset, z ∈ ({d₀, d₁, e} : Finset D) ∨ M.inv z ∈ ({d₀, d₁, e} : Finset D) := by
      intro z hz
      have hT := hface_in_T6 z ((Finset.mem_filter.mp hz).2.trans hd0_in)
      simp only [T6, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [M.inv_inv])
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [M.inv_inv])
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [M.inv_inv])
    have hdisj : ∀ z ∈ Fset, M.inv z ∉ Fset := fun z hz hiz ↦
      hno_both z ⟨(Finset.mem_filter.mp hz).2.trans hd0_in,
        (Finset.mem_filter.mp hiz).2.trans hd0_in⟩
    have hle := hcard_le_pairs Fset {d₀, d₁, e} hcov hdisj
    have h3 : ({d₀, d₁, e} : Finset D).card ≤ 3 := Finset.card_le_three
    omega
  have hge3 := M.three_le_faceSize (M.faceOf d₀)
  have hsz : M.faceSize (M.faceOf d₀) = 3 := by omega
  -- Identify M.faceRot⁻¹ d₀ = e
  have hstep_e : M.faceRot⁻¹ d₀ = e := by
    have hf_inv : M.faceOf (M.faceRot⁻¹ d₀) = M.faceOf x₀ :=
      (M.faceOf_faceRot_inv d₀).trans hd0_in
    have hmem : M.faceRot⁻¹ d₀ ∈ T6 := hface_in_T6 _ hf_inv
    have hv_inv : M.vertOf (M.faceRot⁻¹ d₀) = w₀ := M.vertOf_faceRot_inv d₀
    simp only [T6, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h
    · rw [h] at hv_inv; exact absurd (hv_inv.symm.trans hd₀) hw0_ne_v
    · rw [h] at hf_inv; exact absurd hf_inv hnot_id0
    · rw [h] at hv_inv; exact absurd (hv_inv.symm.trans hd₁) hw0_ne_v
    · rw [h] at hv_inv; exact absurd hv_inv.symm hw01
    · exact h
    · rw [h] at hv_inv; exact absurd (hv_inv.symm.trans he1) hw01
  exact ⟨hstep_e, hsz⟩

end PolyhedralMap

end VertexStarCycle

/-! ### 3. Explicit 12-Dart Tetrahedral Polyhedral Map (`tetrahedronMap`) -/

section TetrahedronMap

open Equiv Equiv.Perm TauCeti

/-- The $12$-element dart type of the complete graph $K_4$: ordered pairs of distinct vertices in
`Fin 4`. -/
abbrev TetraDart : Type := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- Explicit vertex-rotation helper on `Fin 4`: cyclic rotation of the three neighbors of `i`. -/
def tetraNext (i j : Fin 4) : Fin 4 :=
  match i.val, j.val with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | _, _ => j

/-- Inverse of `tetraNext i`. -/
def tetraPrev (i j : Fin 4) : Fin 4 :=
  tetraNext i (tetraNext i j)

/-- The neighbor selected by `tetraNext` is distinct from the source vertex. -/
theorem tetraNext_ne (d : TetraDart) : d.val.1 ≠ tetraNext d.val.1 d.val.2 := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  dsimp only
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Iterating `tetraNext` three times returns to the starting neighbor. -/
theorem tetraNext_cube (d : TetraDart) :
    tetraNext d.val.1 (tetraNext d.val.1 (tetraNext d.val.1 d.val.2)) = d.val.2 := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  dsimp only
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Vertex rotation permutation on `TetraDart`. -/
def tetraRot : Perm TetraDart where
  toFun d := ⟨(d.val.1, tetraNext d.val.1 d.val.2), tetraNext_ne d⟩
  invFun d := ⟨(d.val.1, tetraPrev d.val.1 d.val.2),
    tetraNext_ne ⟨(d.val.1, tetraNext d.val.1 d.val.2), tetraNext_ne d⟩⟩
  left_inv d := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact tetraNext_cube d
  right_inv d := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact tetraNext_cube d

/-- Edge-reversal involution on `TetraDart`. -/
def tetraInv : Perm TetraDart where
  toFun d := ⟨(d.val.2, d.val.1), d.property.symm⟩
  invFun d := ⟨(d.val.2, d.val.1), d.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `tetraInv` is an involution on `TetraDart`. -/
theorem tetraInv_involutive : Function.Involutive tetraInv := fun _ ↦ rfl

/-- `tetraInv` has no fixed points. -/
theorem tetraInv_ne_self (d : TetraDart) : tetraInv d ≠ d := fun h ↦
  d.property (congrArg (fun x : TetraDart ↦ x.val.1) h).symm

private def tetraVertRep (i : Fin 4) : TetraDart :=
  ⟨(i, if i = 0 then 1 else 0), by fin_cases i <;> decide⟩

private def tetraFaceRep (i : Fin 4) : TetraDart :=
  match i.val with
  | 0 => ⟨(1, 3), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | _ => ⟨(0, 1), by decide⟩

private theorem tetraRot_sameCycle_rep (d : TetraDart) :
    tetraRot.SameCycle d (tetraVertRep d.val.1) := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨0, Subtype.ext rfl⟩
    | exact ⟨1, by rw [zpow_one]; exact Subtype.ext rfl⟩
    | exact ⟨2, by change tetraRot (tetraRot _) = _; exact Subtype.ext rfl⟩

/-- Two darts lie in the same `tetraRot`-cycle iff they share the same source vertex. -/
theorem tetraRot_sameCycle_iff (a b : TetraDart) :
    tetraRot.SameCycle a b ↔ a.val.1 = b.val.1 := by
  constructor
  · intro hsc
    have h : ∀ n : ℕ, ((tetraRot ^ n) a).val.1 = a.val.1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    rw [← hn]
    exact (h n).symm
  · intro h
    exact (tetraRot_sameCycle_rep a).trans (h ▸ (tetraRot_sameCycle_rep b).symm)

/-- The omitted vertex opposite to the triangular face of a dart in `TetraDart`. -/
def tetraFaceIdx (d : TetraDart) : Fin 4 :=
  ⟨6 - d.val.1.val - d.val.2.val - (tetraNext d.val.1 d.val.2).val, by
    rcases d with ⟨⟨i, j⟩, hij⟩
    dsimp only
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩

private theorem tetraFace_sameCycle_rep (d : TetraDart) :
    (tetraInv * tetraRot).SameCycle d (tetraFaceRep (tetraFaceIdx d)) := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨0, Subtype.ext rfl⟩
    | exact ⟨1, by rw [zpow_one]; exact Subtype.ext rfl⟩
    | exact ⟨2, by
        change (tetraInv * tetraRot) ((tetraInv * tetraRot) _) = _
        exact Subtype.ext rfl⟩

/-- Two darts lie in the same tetrahedral face cycle iff they have the same `tetraFaceIdx`. -/
theorem tetraFace_sameCycle_iff (a b : TetraDart) :
    (tetraInv * tetraRot).SameCycle a b ↔ tetraFaceIdx a = tetraFaceIdx b := by
  have hpres : ∀ d : TetraDart, tetraFaceIdx ((tetraInv * tetraRot) d) = tetraFaceIdx d := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  constructor
  · intro hsc
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    clear hsc
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hpres]
      exact ih
  · intro h
    exact (tetraFace_sameCycle_rep a).trans (h ▸ (tetraFace_sameCycle_rep b).symm)

/-- Canonical vertex bijection `dartVert tetraRot ≃ Fin 4`. -/
def tetraVertEquiv : dartVert tetraRot ≃ Fin 4 where
  toFun := Quotient.lift (fun d : TetraDart ↦ d.val.1) fun a b h ↦
    (tetraRot_sameCycle_iff a b).mp h
  invFun i := dartVertMk tetraRot ⟨(i, if i = 0 then 1 else 0), by fin_cases i <;> decide⟩
  left_inv q := Quotient.inductionOn q fun d ↦
    dartVertMk_eq_iff.mpr ((tetraRot_sameCycle_iff _ _).mpr rfl)
  right_inv i := rfl

/-- Canonical face bijection `dartVert (tetraInv * tetraRot) ≃ Fin 4`. -/
def tetraFaceEquiv : dartVert (tetraInv * tetraRot) ≃ Fin 4 where
  toFun := Quotient.lift tetraFaceIdx fun a b h ↦ (tetraFace_sameCycle_iff a b).mp h
  invFun i := dartVertMk (tetraInv * tetraRot)
    (match i.val with
     | 0 => ⟨(1, 3), by decide⟩
     | 1 => ⟨(0, 2), by decide⟩
     | 2 => ⟨(0, 3), by decide⟩
     | _ => ⟨(0, 1), by decide⟩)
  left_inv q := Quotient.inductionOn q fun ⟨⟨a, b⟩, hab⟩ ↦ by
    apply dartVertMk_eq_iff.mpr
    rw [tetraFace_sameCycle_iff]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
  right_inv i := by fin_cases i <;> rfl

/-- The explicit $12$-dart tetrahedral polyhedral map realizing $K_4$. -/
def tetrahedronMap : PolyhedralMap TetraDart where
  rot := tetraRot
  inv := tetraInv
  inv_involutive := tetraInv_involutive
  inv_ne_self := tetraInv_ne_self
  pretransitive := by
    let G : Subgroup (Perm TetraDart) :=
      Subgroup.closure ({tetraRot, tetraInv} : Set (Perm TetraDart))
    have hrot_mem : tetraRot ∈ G := Subgroup.subset_closure (by simp)
    have hinv_mem : tetraInv ∈ G := Subgroup.subset_closure (by simp)
    have hsame_v :
        ∀ a b : TetraDart, a.val.1 = b.val.1 → MulAction.orbitRel G TetraDart a b := by
      intro a b h
      obtain ⟨k, hk⟩ := (tetraRot_sameCycle_iff a b).mpr h
      exact ⟨⟨(tetraRot ^ k)⁻¹, inv_mem (zpow_mem hrot_mem k)⟩, by
        change ((tetraRot ^ k)⁻¹ : Perm TetraDart) b = a
        rw [← hk, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
    refine ⟨fun a b ↦ ?_⟩
    have horb : MulAction.orbitRel G TetraDart a b := by
      by_cases hab : a.val.1 = b.val.1
      · exact hsame_v a b hab
      · let c : TetraDart := ⟨(a.val.1, b.val.1), hab⟩
        have h1 := hsame_v a c rfl
        have h2 : MulAction.orbitRel G TetraDart c (tetraInv c) :=
          ⟨⟨tetraInv, hinv_mem⟩, rfl⟩
        have h3 := hsame_v (tetraInv c) b rfl
        exact (MulAction.orbitRel G TetraDart).iseqv.trans
          ((MulAction.orbitRel G TetraDart).iseqv.trans h1 h2) h3
    obtain ⟨g, hg⟩ := horb
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  eulerChar_eq_two := by
    rw [dartEulerChar_def]
    have hV : orbitCount tetraRot = 4 := by
      rw [orbitCount_def]
      change Nat.card (dartVert tetraRot) = 4
      rw [Nat.card_congr tetraVertEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hF : orbitCount (tetraInv * tetraRot) = 4 := by
      rw [orbitCount_def]
      change Nat.card (dartVert (tetraInv * tetraRot)) = 4
      rw [Nat.card_congr tetraFaceEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hE : involutionEdgeCount tetraInv = 6 := by
      have h2 := two_mul_involutionEdgeCount tetraInv_involutive
      have hcard : Fintype.card {d : TetraDart // tetraInv d ≠ d} = 12 := by decide
      omega
    omega
  no_loops := fun d h ↦ d.property ((tetraRot_sameCycle_iff d (tetraInv d)).mp h)
  no_parallel := fun a b h1 h2 ↦ by
    apply Subtype.ext; apply Prod.ext
    · exact (tetraRot_sameCycle_iff a b).mp h1
    · exact (tetraRot_sameCycle_iff (tetraInv a) (tetraInv b)).mp h2
  vertexConnected_three := by
    have hiso : completeGraph (Fin 4) ≃g dartGraph tetraRot tetraInv :=
      { toEquiv := tetraVertEquiv.symm
        map_rel_iff' := fun {i j} ↦ by
          rw [dartGraph_adj_iff tetraInv_involutive, top_adj]
          constructor
          · rintro ⟨hne, _⟩
            exact fun hEq ↦ hne (congrArg tetraVertEquiv.symm hEq)
          · intro hij
            refine ⟨fun hEq ↦ hij (tetraVertEquiv.symm.injective hEq),
              ⟨(i, j), hij⟩, ?_, ?_⟩
            · exact tetraVertEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
            · exact tetraVertEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl) }
    rw [hiso.isVertexConnected_iff, isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun S _ a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; rfl
    · have hadj : ((completeGraph (Fin 4)).induce Sᶜ).Adj a b := Subtype.coe_ne_coe.mpr hab
      exact hadj.reachable

/-- The $1$-skeleton of `tetrahedronMap` is isomorphic to `completeGraph (Fin 4)`. -/
def tetrahedronMapGraphIso : completeGraph (Fin 4) ≃g tetrahedronMap.graph where
  toEquiv := tetraVertEquiv.symm
  map_rel_iff' {i j} := by
    change (dartGraph tetraRot tetraInv).Adj (tetraVertEquiv.symm i) (tetraVertEquiv.symm j) ↔
      (completeGraph (Fin 4)).Adj i j
    rw [dartGraph_adj_iff tetraInv_involutive, top_adj]
    constructor
    · rintro ⟨hne, _⟩
      exact fun hEq ↦ hne (congrArg tetraVertEquiv.symm hEq)
    · intro hij
      refine ⟨fun hEq ↦ hij (tetraVertEquiv.symm.injective hEq), ⟨(i, j), hij⟩, ?_, ?_⟩
      · exact tetraVertEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
      · exact tetraVertEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

end TetrahedronMap

end SimpleGraph
