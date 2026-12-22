module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# Jordan–Schur Representation Dimension Lower Bounds for `SL(2, k)` and `PSL(2, k)`

For a finite field $k$ of odd characteristic and an algebraically closed field $E$ of
characteristic $0$ (in particular $E = \mathbb{C}$), every nontrivial finite-dimensional
$E$-representation of $\mathrm{SL}(2, k)$ or $\mathrm{PSL}(2, k)$ has dimension at least
$(\lvert k \rvert - 1) / 2$.

The proof is completely elementary:
1. If the upper unipotent subgroup $U = \{\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} : x \in k\}$
   acted trivially, then its conjugate lower unipotent subgroup $L$ would also act trivially,
   forcing the entire group $\mathrm{SL}(2, k) = \langle U, L \rangle$ to act trivially.
2. Restricting to $W = \mathrm{im}(\rho(u(x_0)) - I) \ne 0$ for an element $x_0 \in k$ with
   $\rho(u(x_0)) \ne I$, a minimal nonzero $U$-invariant subspace $W_0 \le W$ yields a common
   eigenvector $v_0 \ne 0$ with a nontrivial additive eigencharacter $\chi \colon k \to E^\times$.
3. Conjugating by determinant-one diagonal matrices $\mathrm{diag}(t, t^{-1})$
   ($t \in k^\times$) transports $v_0$ to common $U$-eigenvectors with eigencharacters
   $x \mapsto \chi(t^{-2} x)$, which are pairwise distinct across the $(\lvert k \rvert - 1) / 2$
   squares in $k^\times$, hence linearly independent in $V$.

## Main declarations

* `Matrix.SpecialLinearGroup.finrank_ge_of_nontrivial_representation`: Jordan–Schur lower bound
  `(Fintype.card k - 1) / 2 ≤ Module.finrank E V` for `SL(2, k)`.
* `Matrix.ProjectiveSpecialLinearGroup.finrank_ge_of_nontrivial_representation`: Jordan–Schur
  lower bound `(Fintype.card k - 1) / 2 ≤ Module.finrank E V` for `PSL(2, k)`.
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

section JordanSchur

private lemma transvection_conj_upper_lower {k : Type*} [Field k] (x : k) :
    let S : SL(2, k) := ⟨Matrix.of ![![0, -1], ![1, 0]], by
      rw [Matrix.det_fin_two]; simp⟩
    S * transvection (zero_ne_one' (Fin 2)) x * S⁻¹ =
      transvection (one_ne_zero' (Fin 2)) (-x) := by
  intro S
  apply Subtype.ext
  have hSinv : ((S⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = Matrix.of ![![0, 1], ![-1, 0]] := by
    rw [coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.adjugate_fin_two]
  rw [coe_mul, coe_mul, hSinv, transvection_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

private lemma diag2nUnit_mul_transvection_mul_inv {k : Type*} [Field k] (t : kˣ) (x : k) :
    diag2nUnit (zero_ne_one' (Fin 2)) t * transvection (zero_ne_one' (Fin 2)) x *
      (diag2nUnit (zero_ne_one' (Fin 2)) t)⁻¹ =
      transvection (zero_ne_one' (Fin 2)) ((t : k) ^ 2 * x) := by
  rw [diag2nUnit_inv]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2nUnit_coe, diag2nUnit_coe, transvection_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  ring

private lemma transvection_pow_eq {R : Type*} [CommRing R] {i j : Fin 2} (hij : i ≠ j) (x : R) :
    ∀ n : ℕ, transvection hij x ^ n = transvection hij ((n : R) * x)
  | 0 => by simp [transvection_coeff_zero]
  | n + 1 => by
    rw [pow_succ, transvection_pow_eq hij x n, ← transvection_add]
    congr 1; push_cast; ring

private lemma linearIndependent_of_distinct_characters {k E V : Type*}
    [Field E] [AddCommGroup V] [Module E V]
    (u : k → V →ₗ[E] V) {ι : Type*} (v : ι → V) (χ : ι → k → E)
    (hv : ∀ i, v i ≠ 0)
    (heig : ∀ i x, u x (v i) = χ i x • v i)
    (hinj : Function.Injective χ) :
    LinearIndependent E v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i his
    by_cases hcard : s.card ≤ 1
    · have hs_eq : s = {i} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨his, fun j hj ↦ ?_⟩
        by_contra hji
        have h2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨i, his, j, hj, fun h ↦ hji h.symm⟩
        omega
      rw [hs_eq, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv i)
    · have h1lt : 1 < s.card := by omega
      obtain ⟨j, hjs, hji⟩ : ∃ j ∈ s, j ≠ i := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
        by_cases hai : a = i
        · exact ⟨b, hb, fun h ↦ hab (hai.trans h.symm)⟩
        · exact ⟨a, ha, hai⟩
      have hχne : χ i ≠ χ j := fun hEq ↦ hji (hinj hEq).symm
      obtain ⟨x, hx⟩ : ∃ x, χ i x ≠ χ j x := by
        by_contra! h; exact hχne (funext h)
      let s' : Finset ι := s.erase j
      have hss' : s' ⊂ s := Finset.erase_ssubset hjs
      have hsum' : ∑ l ∈ s', (c l * (χ l x - χ j x)) • v l = 0 := by
        have happly : u x (∑ l ∈ s, c l • v l) - χ j x • (∑ l ∈ s, c l • v l) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at happly
        have hterm : ∑ l ∈ s, (u x (c l • v l) - χ j x • (c l • v l)) =
            ∑ l ∈ s, (c l * (χ l x - χ j x)) • v l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, heig l x, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        rw [hterm, ← Finset.add_sum_erase _ _ hjs] at happly
        simpa [s'] using happly
      have his' : i ∈ s' := Finset.mem_erase.mpr ⟨hji.symm, his⟩
      have hmul0 : c i * (χ i x - χ j x) = 0 :=
        ih s' hss' (fun l ↦ c l * (χ l x - χ j x)) hsum' i his'
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hx)

private lemma exists_upper_transvection_ne_id {k E V : Type*}
    [Field k] [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E SL(2, k) V) (hnt : ∃ g : SL(2, k), ρ g ≠ LinearMap.id) :
    ∃ x₀ : k, ρ (transvection (zero_ne_one' (Fin 2)) x₀) ≠ LinearMap.id := by
  by_contra! hall
  obtain ⟨g, hg⟩ := hnt
  apply hg
  refine Matrix.SL2.transvection_induction (fun M : SL(2, k) ↦ ρ M = LinearMap.id) ?_ ?_ g
  · intro i j hij a
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hall a
    · let S : SL(2, k) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
      have hconj : transvection (one_ne_zero' (Fin 2)) a =
          S * transvection (zero_ne_one' (Fin 2)) (-a) * S⁻¹ := by
        simpa [S] using (transvection_conj_upper_lower (-a)).symm
      rw [hconj, map_mul, map_mul, hall (-a)]
      have hinv : ρ S * LinearMap.id * ρ S⁻¹ = ρ (S * S⁻¹) := by rw [map_mul]; rfl
      rw [hinv, mul_inv_cancel, map_one]; rfl
    · exact absurd rfl hij
  · intro A B hA hB
    rw [map_mul, hA, hB]; rfl

private lemma exists_nontrivial_unipotent_eigenvector {k E V : Type*}
    [Field k] [Finite k] [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E SL(2, k) V) {x₀ : k}
    (hx₀ : ρ (transvection (zero_ne_one' (Fin 2)) x₀) ≠ LinearMap.id) :
    ∃ (v₀ : V) (χ : k → E), v₀ ≠ 0 ∧ χ 0 = 1 ∧ χ x₀ ≠ 1 ∧
      (∀ x y : k, χ (x + y) = χ x * χ y) ∧
      (∀ x : k, ρ (transvection (zero_ne_one' (Fin 2)) x) v₀ = χ x • v₀) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let u : k → SL(2, k) := fun x ↦ transvection (zero_ne_one' (Fin 2)) x
  have hu_add : ∀ x y : k, u (x + y) = u x * u y := fun x y ↦ transvection_add _ x y
  have hu_comm : ∀ x y : k, u x * u y = u y * u x := fun x y ↦ by
    rw [← hu_add, add_comm, hu_add]
  let p : ℕ := ringChar k
  have hp_prime : p.Prime := CharP.char_is_prime k p
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hu_pow : ∀ x : k, u x ^ p = 1 := fun x ↦ by
    rw [transvection_pow_eq, CharP.cast_eq_zero, zero_mul, transvection_coeff_zero]
  let T₀ : V →ₗ[E] V := ρ (u x₀) - LinearMap.id
  let W : Submodule E V := LinearMap.range T₀
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot; apply hx₀; ext v
    have hv : T₀ v ∈ W := LinearMap.mem_range_self T₀ v
    rw [hbot, Submodule.mem_bot] at hv
    exact sub_eq_zero.mp hv
  have hW_inv : ∀ x : k, ∀ w ∈ W, ρ (u x) w ∈ W := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨ρ (u x) v, ?_⟩
    have hcomm_lin : ρ (u x) ∘ₗ ρ (u x₀) = ρ (u x₀) ∘ₗ ρ (u x) := by
      change ρ (u x) * ρ (u x₀) = ρ (u x₀) * ρ (u x)
      rw [← map_mul, ← map_mul, hu_comm]
    have h1 := LinearMap.congr_fun hcomm_lin v
    simp only [LinearMap.comp_apply] at h1
    simp only [T₀, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h1]
  have hW_no_fix : ∀ w ∈ W, ρ (u x₀) w = w → w = 0 := by
    rintro _ ⟨v, rfl⟩ hfix
    have hpow_fix : ∀ j : ℕ, (ρ (u x₀) ^ j) (T₀ v) = T₀ v := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    have hsum_eq : (p : E) • T₀ v = ∑ j ∈ Finset.range p, (ρ (u x₀) ^ j) (T₀ v) := by
      simp [hpow_fix, Nat.cast_smul_eq_nsmul]
    have htele : ∀ m : ℕ, ∑ j ∈ Finset.range m, (ρ (u x₀) ^ j) (T₀ v) =
        (ρ (u x₀) ^ m) v - v := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hterm : (ρ (u x₀) ^ m) (T₀ v) = (ρ (u x₀) ^ (m + 1)) v - (ρ (u x₀) ^ m) v := by
          simp only [T₀, LinearMap.sub_apply, LinearMap.id_apply, map_sub, pow_succ,
            mul_apply_eq_comp]
        rw [hterm]; abel
    have hpow1 : (ρ (u x₀) ^ p) v = v := by rw [← map_pow, hu_pow, map_one]; rfl
    have hzero : (p : E) • T₀ v = 0 := by rw [hsum_eq, htele p, hpow1, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left hp_ne
  let P : ℕ → Prop := fun d ↦ ∃ U : Submodule E V, U ≤ W ∧ U ≠ ⊥ ∧
    (∀ x : k, ∀ w ∈ U, ρ (u x) w ∈ U) ∧ Module.finrank E U = d
  have hP_ex : ∃ d, P d := ⟨Module.finrank E W, W, le_rfl, hW_ne_bot, hW_inv, rfl⟩
  let d₀ := Nat.find hP_ex
  obtain ⟨W₀, hW₀_le, hW₀_ne, hW₀_inv, hW₀_dim⟩ := Nat.find_spec hP_ex
  have hW₀_min : ∀ U : Submodule E V, U ≤ W₀ → U ≠ ⊥ →
      (∀ x : k, ∀ w ∈ U, ρ (u x) w ∈ U) → U = W₀ := by
    intro U hU_le hU_ne hU_inv
    have hdim_le : Module.finrank E U ≤ Module.finrank E W₀ := Submodule.finrank_mono hU_le
    have hdim_ge : d₀ ≤ Module.finrank E U :=
      Nat.find_min' hP_ex ⟨U, hU_le.trans hW₀_le, hU_ne, hU_inv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hU_le (le_antisymm hdim_le (hW₀_dim ▸ hdim_ge))
  have _ : Nontrivial W₀ := Submodule.nontrivial_iff_ne_bot.mpr hW₀_ne
  have hex_eig : ∀ x : k, ∃ c : E, ∀ w ∈ W₀, ρ (u x) w = c • w := by
    intro x
    let f_x : Module.End E W₀ := (ρ (u x)).restrict (hW₀_inv x)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f_x
    let E_c : Submodule E V := (Module.End.eigenspace f_x c).map W₀.subtype
    have hEc_le : E_c ≤ W₀ := by rintro _ ⟨w, _, rfl⟩; exact w.property
    have hEc_ne : E_c ≠ ⊥ := by
      rw [Module.End.HasEigenvalue] at hc
      intro hbot; apply hc; ext w
      constructor
      · intro hw
        have hmem : (w : V) ∈ E_c := ⟨w, hw, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · intro hw; rw [Submodule.mem_bot] at hw; subst hw; exact Submodule.zero_mem _
    have hEc_inv : ∀ y : k, ∀ w ∈ E_c, ρ (u y) w ∈ E_c := by
      rintro y _ ⟨w, hw, rfl⟩
      refine ⟨⟨ρ (u y) w.val, hW₀_inv y w.val w.property⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      have hcomm_lin : ρ (u x) (ρ (u y) w.val) = ρ (u y) (ρ (u x) w.val) := by
        change (ρ (u x) * ρ (u y)) w.val = (ρ (u y) * ρ (u x)) w.val
        rw [← map_mul, ← map_mul, hu_comm]
      have hw_eig : f_x w = c • w := (Module.End.mem_eigenspace_iff).mp hw
      have hw' : ρ (u x) w.val = c • w.val := congrArg Subtype.val hw_eig
      change ρ (u x) (ρ (u y) w.val) = c • ρ (u y) w.val
      rw [hcomm_lin, hw', map_smul]
    have hEc_eq : E_c = W₀ := hW₀_min E_c hEc_le hEc_ne hEc_inv
    refine ⟨c, fun w hw ↦ ?_⟩
    rw [← hEc_eq] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have hw'_eig : f_x w' = c • w' := (Module.End.mem_eigenspace_iff).mp hw'
    exact congrArg Subtype.val hw'_eig
  choose χ hχ using hex_eig
  obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀_ne
  refine ⟨v₀, χ, hv₀_ne, ?_, ?_, ?_, fun x ↦ hχ x v₀ hv₀W⟩
  · have h1 : χ 0 • v₀ = (1 : E) • v₀ := by
      rw [← hχ 0 v₀ hv₀W, show u 0 = 1 from transvection_coeff_zero _, map_one, one_smul]; rfl
    exact smul_left_injective E hv₀_ne h1
  · intro h1; apply hv₀_ne
    refine hW_no_fix v₀ (hW₀_le hv₀W) ?_
    rw [hχ x₀ v₀ hv₀W, h1, one_smul]
  · intro x y
    have h1 : χ (x + y) • v₀ = (χ x * χ y) • v₀ := by
      calc χ (x + y) • v₀ = ρ (u (x + y)) v₀ := (hχ (x + y) v₀ hv₀W).symm
        _ = ρ (u x) (ρ (u y) v₀) := by rw [hu_add, map_mul]; rfl
        _ = ρ (u x) (χ y • v₀) := by rw [hχ y v₀ hv₀W]
        _ = χ y • (ρ (u x) v₀) := map_smul _ _ _
        _ = χ y • (χ x • v₀) := by rw [hχ x v₀ hv₀W]
        _ = (χ x * χ y) • v₀ := by rw [smul_smul, mul_comm]
    exact smul_left_injective E hv₀_ne h1

/-- **Jordan–Schur lower bound for `SL(2, k)`.** Let `k` be a finite field of odd characteristic and
`E` an algebraically closed field of characteristic `0` (in particular `E = ℂ`). Every nontrivial
finite-dimensional `E`-representation of `SL(2, k)` has dimension at least
`(Fintype.card k - 1) / 2`. -/
theorem finrank_ge_of_nontrivial_representation {k E V : Type*}
    [Field k] [Fintype k] [NeZero (2 : k)]
    [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E SL(2, k) V) (hnt : ∃ g : SL(2, k), ρ g ≠ LinearMap.id) :
    (Fintype.card k - 1) / 2 ≤ Module.finrank E V := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_upper_transvection_ne_id ρ hnt
  obtain ⟨v₀, χ, hv₀_ne, hχ_zero, hχ_x₀, hχ_add, hχ⟩ :=
    exists_nontrivial_unipotent_eigenvector ρ hx₀
  let u : k → SL(2, k) := fun x ↦ transvection (zero_ne_one' (Fin 2)) x
  let sqHom : kˣ →* kˣ :=
    { toFun := fun t ↦ t ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b ↦ mul_pow a b 2 }
  let S : Subgroup kˣ := sqHom.range
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hker_eq : (sqHom.ker : Set kˣ) = {1, -1} := by
      ext t
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff,
        sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · intro ht
        have hval : (t : k) ^ 2 = 1 := congrArg Units.val ht
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      · rintro (rfl | rfl)
        · simp
        · ext; simp
    have h1ne : (1 : kˣ) ≠ -1 := by
      intro h
      have hval := congrArg Units.val h
      simp only [Units.val_one, Units.val_neg] at hval
      exact NeZero.ne (2 : k) (by linear_combination hval)
    change Nat.card (sqHom.ker : Set kˣ) = 2
    rw [Nat.card_coe_set_eq, hker_eq, Set.ncard_pair h1ne]
  have hS_card : Fintype.card S = (Fintype.card k - 1) / 2 := by
    have hlag := Subgroup.card_mul_index sqHom.ker
    rw [hker_card] at hlag
    have hidx : sqHom.ker.index = Nat.card S := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at hlag
    omega
  choose lift hlift using fun s : S ↦ s.property
  let vec : S → V := fun s ↦ ρ (diag2nUnit (zero_ne_one' (Fin 2)) (lift s)) v₀
  let charS : S → k → E := fun s x ↦ χ (((s.val⁻¹ : kˣ) : k) * x)
  have hvec_ne : ∀ s : S, vec s ≠ 0 := by
    intro s h0; apply hv₀_ne
    have h1 := congrArg (ρ (diag2nUnit (zero_ne_one' (Fin 2)) (lift s))⁻¹) h0
    rw [map_zero] at h1
    have h2 : ρ (diag2nUnit (zero_ne_one' (Fin 2)) (lift s))⁻¹ (vec s) = v₀ := by
      change (ρ (diag2nUnit (zero_ne_one' (Fin 2)) (lift s))⁻¹ *
        ρ (diag2nUnit (zero_ne_one' (Fin 2)) (lift s))) v₀ = v₀
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    exact h2.symm.trans h1
  have hvec_eig : ∀ (s : S) (x : k), ρ (u x) (vec s) = charS s x • vec s := by
    intro s x
    let d := diag2nUnit (zero_ne_one' (Fin 2)) (lift s)
    have hconj : u x * d = d * u (((s.val⁻¹ : kˣ) : k) * x) := by
      have hsq : ((lift s : k) ^ 2) = (s.val : k) := congrArg Units.val (hlift s)
      have hc := diag2nUnit_mul_transvection_mul_inv (lift s) (((s.val⁻¹ : kˣ) : k) * x)
      rw [hsq, ← mul_assoc, Units.mul_inv, one_mul] at hc
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm
    calc ρ (u x) (vec s) = (ρ (u x) * ρ d) v₀ := rfl
      _ = ρ (u x * d) v₀ := by rw [map_mul]
      _ = ρ (d * u (((s.val⁻¹ : kˣ) : k) * x)) v₀ := by rw [hconj]
      _ = ρ d (ρ (u (((s.val⁻¹ : kˣ) : k) * x)) v₀) := by rw [map_mul]; rfl
      _ = ρ d (charS s x • v₀) := by rw [hχ]
      _ = charS s x • vec s := map_smul _ _ _
  have hcharS_inj : Function.Injective charS := by
    intro s₁ s₂ hEq
    by_contra hne
    set a : k := ((s₁.val⁻¹ : kˣ) : k) - ((s₂.val⁻¹ : kˣ) : k)
    have hdiff : a ≠ 0 := by
      intro h0; apply hne; apply Subtype.ext
      exact inv_injective (Units.ext (sub_eq_zero.mp h0))
    have hEq_at := congrFun hEq (a⁻¹ * x₀)
    have hsub : χ (((s₁.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) =
        χ x₀ * χ (((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) := by
      rw [← hχ_add]; congr 1
      have ha1 : a * (a⁻¹ * x₀) = x₀ := by rw [← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
      linear_combination ha1
    have hχ_ne0 : χ (((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) ≠ 0 := by
      intro h0
      have h1 := hχ_add (((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) (-(((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)))
      rw [add_neg_cancel, hχ_zero, h0, zero_mul] at h1
      exact one_ne_zero h1
    have h1 : χ x₀ * χ (((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) =
        1 * χ (((s₂.val⁻¹ : kˣ) : k) * (a⁻¹ * x₀)) := by
      rw [← hsub, one_mul]; exact hEq_at
    exact hχ_x₀ (mul_right_cancel₀ hχ_ne0 h1)
  have hli : LinearIndependent E vec :=
    linearIndependent_of_distinct_characters (fun x ↦ ρ (u x)) vec charS hvec_ne hvec_eig hcharS_inj
  rw [← hS_card]
  exact hli.fintype_card_le_finrank

end JordanSchur

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Jordan–Schur lower bound for `PSL(2, k)`.** Let `k` be a finite field of odd characteristic
and `E` an algebraically closed field of characteristic `0` (in particular `E = ℂ`). Every
nontrivial finite-dimensional `E`-representation of `PSL(2, k)` has dimension at least
`(Fintype.card k - 1) / 2`. -/
theorem finrank_ge_of_nontrivial_representation {k E V : Type*}
    [Field k] [Fintype k] [NeZero (2 : k)]
    [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E PSL(2, k) V) (hnt : ∃ g : PSL(2, k), ρ g ≠ LinearMap.id) :
    (Fintype.card k - 1) / 2 ≤ Module.finrank E V := by
  let ρSL : Representation E SL(2, k) V :=
    ρ.comp (QuotientGroup.mk' (Subgroup.center SL(2, k)))
  refine Matrix.SpecialLinearGroup.finrank_ge_of_nontrivial_representation ρSL ?_
  obtain ⟨g, hg⟩ := hnt
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨M, hg⟩

end Matrix.ProjectiveSpecialLinearGroup
