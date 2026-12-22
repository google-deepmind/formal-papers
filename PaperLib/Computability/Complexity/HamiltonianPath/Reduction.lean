module

public import PaperLib.Computability.Complexity.HamiltonianPath.SipserReduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Three-Vertex Split Reduction and $\mathrm{NP}$-Completeness of $(s, t)$-Hamiltonian Path

Formalizes the three-vertex split polynomial-time many-one reduction
(`Computability.dirHamSTToHamST`) mapping each `I : DirHamSTInstance` ($n$ vertices) to an
undirected simple graph on $3n$ vertices by splitting each vertex $u$ into
$u_{\mathrm{in}} - u_{\mathrm{mid}} - u_{\mathrm{out}}$ and joining
$u_{\mathrm{out}} - v_{\mathrm{in}}$ for $u \neq v$ with $D.\mathrm{Adj}\ u\ v$, setting
`source = s_in` and `target = t_out`, establishing unconditional $\mathrm{NP}$-completeness of
`hamSTLanguage` under standard Lean axioms.

## Main declarations

- `Computability.splitAdj`, `Computability.splitAdj_def`, `Computability.dirHamSTToHamST`,
  `Computability.dirHamSTToHamST_def`, `Computability.dirHamSTToHamST_numVertices`,
  `Computability.dirHamSTToHamST_source`, `Computability.dirHamSTToHamST_target`,
  `Computability.dirHamSTToHamST_mem_iff`, `Computability.computableInPolyTime_dirHamSTToHamST`,
  `Computability.polyTimeManyOneReducible_dirHamST_hamST`,
  `Computability.hamSTLanguage_isNPHard`, `Computability.hamSTLanguage_isNPComplete`,
  `Computability.inP_hamSTLanguage_iff_eq`,
  `Computability.dirHamSTToHamST_yesWitness_mem`,
  `Computability.dirHamSTToHamST_noWitness_not_mem`.

## References

* Peter Dankelmann, *On the Wiener Index of Orientations of Graphs*, arXiv:2209.08946 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability
/-! ### Section 1: Three-Vertex Split Reduction to Undirected $(s, t)$-Hamiltonian Path -/

/-- Undirected adjacency relation on `Fin (3 * n)` obtained by splitting each vertex `u` of `D`
into `3 * u - (3 * u + 1) - (3 * u + 2)` and connecting `(3 * u + 2) - (3 * v)` for `u ≠ v`
with `D.Adj u v`. -/
def splitAdj (n : ℕ) (D : Digraph (Fin n)) (x y : Fin (3 * n)) : Prop :=
  x ≠ y ∧
  ((x.val / 3 = y.val / 3 ∧
      ((x.val % 3 = 0 ∧ y.val % 3 = 1) ∨ (x.val % 3 = 1 ∧ y.val % 3 = 0) ∨
       (x.val % 3 = 1 ∧ y.val % 3 = 2) ∨ (x.val % 3 = 2 ∧ y.val % 3 = 1))) ∨
   (x.val / 3 ≠ y.val / 3 ∧
      ((x.val % 3 = 2 ∧ y.val % 3 = 0 ∧ D.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) ∨
       (y.val % 3 = 2 ∧ x.val % 3 = 0 ∧ D.Adj ⟨y.val / 3, by omega⟩ ⟨x.val / 3, by omega⟩))))

lemma splitAdj_def (n : ℕ) (D : Digraph (Fin n)) (x y : Fin (3 * n)) :
    splitAdj n D x y =
      (x ≠ y ∧
      ((x.val / 3 = y.val / 3 ∧
          ((x.val % 3 = 0 ∧ y.val % 3 = 1) ∨ (x.val % 3 = 1 ∧ y.val % 3 = 0) ∨
           (x.val % 3 = 1 ∧ y.val % 3 = 2) ∨ (x.val % 3 = 2 ∧ y.val % 3 = 1))) ∨
       (x.val / 3 ≠ y.val / 3 ∧
          ((x.val % 3 = 2 ∧ y.val % 3 = 0 ∧ D.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) ∨
           (y.val % 3 = 2 ∧ x.val % 3 = 0 ∧
               D.Adj ⟨y.val / 3, by omega⟩ ⟨x.val / 3, by omega⟩))))) := rfl

private lemma splitAdj_symm {n : ℕ} {D : Digraph (Fin n)} {x y : Fin (3 * n)}
    (h : splitAdj n D x y) : splitAdj n D y x :=
  ⟨h.1.symm, h.2.elim (fun ⟨hd, hm⟩ ↦ Or.inl ⟨hd.symm, by tauto⟩)
    (fun ⟨hd, hm⟩ ↦ Or.inr ⟨hd.symm, by tauto⟩)⟩

private lemma splitAdj_congr {n : ℕ} {D : Digraph (Fin n)} {x₁ y₁ x₂ y₂ : Fin (3 * n)}
    (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) (h : splitAdj n D x₁ y₁) :
    splitAdj n D x₂ y₂ := by
  cases x₁; cases y₁; cases x₂; cases y₂; simp only at hx hy; subst hx hy; exact h

/-- Three-vertex split Karp reduction mapping `I : DirHamSTInstance` with $n$ vertices to an
undirected `HamSTInstance` on $3n$ vertices (`u ↦ (3u, 3u + 1, 3u + 2)`), with
`source = 3 * I.source` and `target = 3 * I.target + 2`. -/
def dirHamSTToHamST (I : DirHamSTInstance) : HamSTInstance where
  n := 3 * I.n
  graph :=
    { Adj := splitAdj I.n I.digraph
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
        (fun ⟨hd, hm⟩ ↦ Or.inl ⟨hd.symm, by tauto⟩)
        (fun ⟨hd, hm⟩ ↦ Or.inr ⟨hd.symm, by tauto⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  source := ⟨3 * I.source.val, by omega⟩
  target := ⟨3 * I.target.val + 2, by omega⟩

lemma dirHamSTToHamST_def (I : DirHamSTInstance) :
    dirHamSTToHamST I =
      { n := 3 * I.n
        graph :=
          { Adj := splitAdj I.n I.digraph
            symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
              (fun ⟨hd, hm⟩ ↦ Or.inl ⟨hd.symm, by tauto⟩)
              (fun ⟨hd, hm⟩ ↦ Or.inr ⟨hd.symm, by tauto⟩)⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
        source := ⟨3 * I.source.val, by omega⟩
        target := ⟨3 * I.target.val + 2, by omega⟩ } := rfl

@[simp, grind =] lemma dirHamSTToHamST_numVertices (I : DirHamSTInstance) :
    (dirHamSTToHamST I).n = 3 * I.n := rfl

@[simp, grind =] lemma dirHamSTToHamST_source (I : DirHamSTInstance) :
    (dirHamSTToHamST I).source.val = 3 * I.source.val := rfl

@[simp, grind =] lemma dirHamSTToHamST_target (I : DirHamSTInstance) :
    (dirHamSTToHamST I).target.val = 3 * I.target.val + 2 := rfl

private lemma splitAdj_mid_neighbors {n : ℕ} {D : Digraph (Fin n)} (w : Fin n)
    {z : Fin (3 * n)} (hadj : splitAdj n D ⟨3 * w.val + 1, by omega⟩ z) :
    z.val = 3 * w.val ∨ z.val = 3 * w.val + 2 := by
  dsimp only [splitAdj] at hadj
  rcases hadj with ⟨_, ⟨hd, hm⟩ | ⟨_, hm⟩⟩
  · have hdiv : (3 * w.val + 1) / 3 = w.val := by omega
    have hmod : (3 * w.val + 1) % 3 = 1 := by omega
    rw [hdiv] at hd; rw [hmod] at hm
    rcases hm with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
  · have hmod : (3 * w.val + 1) % 3 = 1 := by omega
    rw [hmod] at hm; rcases hm with ⟨h2, _⟩ | ⟨_, h0, _⟩ <;> omega

/-- Exact soundness and completeness of the 3-vertex split reduction:
`dirHamSTToHamST I ∈ hamSTLanguage` if and only if `I ∈ dirHamSTLanguage`. -/
theorem dirHamSTToHamST_mem_iff (I : DirHamSTInstance) :
    dirHamSTToHamST I ∈ hamSTLanguage ↔ I ∈ dirHamSTLanguage := by
  rw [mem_hamSTLanguage_iff, mem_dirHamSTLanguage_iff,
    SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv,
    Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv]
  dsimp only [dirHamSTToHamST]
  constructor
  · rintro ⟨f, hf0, hflast, hfadj⟩
    let fv : ℕ → ℕ := fun k ↦ if hk : k < 3 * I.n then (f ⟨k, hk⟩).val else 0
    have hfv_eq : ∀ {k} (hk : k < 3 * I.n), fv k = (f ⟨k, hk⟩).val := fun hk ↦ dite_eq_left hk
    have hfv_lt : ∀ {k} (hk : k < 3 * I.n), fv k < 3 * I.n := by
      intro k hk; rw [hfv_eq hk]; exact (f ⟨k, hk⟩).isLt
    have hfv_inj : ∀ {k₁ k₂}, k₁ < 3 * I.n → k₂ < 3 * I.n → fv k₁ = fv k₂ → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ heq
      rw [hfv_eq hk₁, hfv_eq hk₂] at heq; exact Fin.ext_iff.mp (f.injective (Fin.ext heq))
    have hfv_adj : ∀ k (hk : k + 1 < 3 * I.n),
        splitAdj I.n I.digraph ⟨fv k, hfv_lt (by omega)⟩ ⟨fv (k + 1), hfv_lt hk⟩ :=
      fun k hk ↦ by
        have hk1 : k < 3 * I.n - 1 := by omega
        refine splitAdj_congr ?_ ?_ (hfadj ⟨k, hk1⟩)
        · exact (congrArg (fun x : Fin (3 * I.n) ↦ (f x).val) (Fin.ext rfl)).trans
            (hfv_eq (by omega)).symm
        · exact (congrArg (fun x : Fin (3 * I.n) ↦ (f x).val) (Fin.ext rfl)).trans
            (hfv_eq hk).symm
    have hfv0 : fv 0 = 3 * I.source.val := by rw [hfv_eq (by omega)]; exact congrArg Fin.val hf0
    have hfvlast : fv (3 * I.n - 1) = 3 * I.target.val + 2 := by
      rw [hfv_eq (by omega)]; exact congrArg Fin.val hflast
    have hmid : ∀ w : Fin I.n,
        ∃ p : ℕ, 0 < p ∧ p + 1 < 3 * I.n ∧ fv p = 3 * w.val + 1 ∧
          ((fv (p - 1) = 3 * w.val ∧ fv (p + 1) = 3 * w.val + 2) ∨
           (fv (p - 1) = 3 * w.val + 2 ∧ fv (p + 1) = 3 * w.val)) := by
      intro w
      let mid : Fin (3 * I.n) := ⟨3 * w.val + 1, by omega⟩
      let p := (f.symm mid).val
      have hp_lt : p < 3 * I.n := (f.symm mid).isLt
      have hfp_fin : f ⟨p, hp_lt⟩ = mid := by
        have : (⟨p, hp_lt⟩ : Fin (3 * I.n)) = f.symm mid := rfl
        rw [this]; exact f.apply_symm_apply mid
      have hfp : fv p = 3 * w.val + 1 := (hfv_eq hp_lt).trans (congrArg Fin.val hfp_fin)
      have hp1 : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by rw [hp0, hfv0] at hfp; omega
      have hp2 : p + 1 < 3 * I.n := by
        by_contra hge
        have hpl : p = 3 * I.n - 1 := by omega
        rw [hpl, hfvlast] at hfp; omega
      have hadj1 : splitAdj I.n I.digraph mid ⟨fv (p - 1), hfv_lt (by omega)⟩ :=
        splitAdj_congr ((congrArg fv (by omega : (p - 1) + 1 = p)).trans hfp) rfl
          (splitAdj_symm (hfv_adj (p - 1) (by omega)))
      have hadj2 : splitAdj I.n I.digraph mid ⟨fv (p + 1), hfv_lt hp2⟩ :=
        splitAdj_congr hfp rfl (hfv_adj p hp2)
      have hne12 : fv (p - 1) ≠ fv (p + 1) := fun heq ↦ by
        have := hfv_inj (by omega) (by omega) heq; omega
      rcases splitAdj_mid_neighbors w hadj1 with h1 | h1 <;>
        rcases splitAdj_mid_neighbors w hadj2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne12
      · exact ⟨p, hp1, hp2, hfp, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨p, hp1, hp2, hfp, Or.inr ⟨h1, h2⟩⟩
      · exact absurd (h1.trans h2.symm) hne12
    have hstep_mid : ∀ (w : Fin I.n) (q : ℕ), q + 2 < 3 * I.n →
        fv q = 3 * w.val → (0 < q → fv (q - 1) % 3 = 2) →
        fv (q + 1) = 3 * w.val + 1 ∧ fv (q + 2) = 3 * w.val + 2 := by
      intro w q hq hq0 hprev
      obtain ⟨p, hp1, hp2, hfp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hmid w
      · have hp_eq : p - 1 = q := hfv_inj (by omega) (by omega) (h1.trans hq0.symm)
        have hp_val : p = q + 1 := by omega
        refine ⟨by rw [← hp_val]; exact hfp, by rw [show q + 2 = p + 1 by omega]; exact h2⟩
      · exfalso
        have hp_eq : p + 1 = q := hfv_inj (by omega) (by omega) (h2.trans hq0.symm)
        have hqpos : 0 < q := by omega
        have hpq : p = q - 1 := by omega
        have hmod2 := hprev hqpos
        rw [← hpq, hfp] at hmod2; omega
    have hchain : ∀ r : ℕ, r < I.n →
        ∃ u : Fin I.n,
          fv (3 * r) = 3 * u.val ∧ fv (3 * r + 1) = 3 * u.val + 1 ∧
              fv (3 * r + 2) = 3 * u.val + 2 := by
      intro r
      induction r with
      | zero =>
        intro hr
        obtain ⟨h1, h2⟩ := hstep_mid I.source 0 (by omega) hfv0 (fun h ↦ by omega)
        exact ⟨I.source, hfv0, h1, h2⟩
      | succ r ih =>
        intro hr1
        obtain ⟨u, hu0, hu1, hu2⟩ := ih (by omega)
        have hr3_lt : 3 * r + 3 < 3 * I.n := by omega
        have hadj_cross : splitAdj I.n I.digraph ⟨3 * u.val + 2, by omega⟩
            ⟨fv (3 * r + 3), hfv_lt hr3_lt⟩ :=
          splitAdj_congr hu2 rfl (hfv_adj (3 * r + 2) hr3_lt)
        have hne_mid : fv (3 * r + 3) ≠ 3 * u.val + 1 := fun heq ↦ by
          have := hfv_inj hr3_lt (by omega) (heq.trans hu1.symm); omega
        have hv_ex : ∃ v : Fin I.n, fv (3 * r + 3) = 3 * v.val := by
          rcases hadj_cross with ⟨_, ⟨hd, hm⟩ | ⟨_, hm⟩⟩
          · dsimp only at hd hm
            have hdiv : (3 * u.val + 2) / 3 = u.val := by omega
            have hmod : (3 * u.val + 2) % 3 = 2 := by omega
            rw [hdiv] at hd; rw [hmod] at hm
            rcases hm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
            · omega
            · omega
            · omega
            · exact absurd (by omega : fv (3 * r + 3) = 3 * u.val + 1) hne_mid
          · dsimp only at hm
            rcases hm with ⟨_, h0, _⟩ | ⟨_, h0, _⟩
            · have hv_lt : fv (3 * r + 3) / 3 < I.n := Nat.div_lt_of_lt_mul (hfv_lt hr3_lt)
              have heq3 : fv (3 * r + 3) = 3 * (fv (3 * r + 3) / 3) := by
                conv_lhs => rw [← Nat.div_add_mod (fv (3 * r + 3)) 3, h0, Nat.add_zero]
              exact ⟨⟨fv (3 * r + 3) / 3, hv_lt⟩, heq3⟩
            · omega
        obtain ⟨v, hv0⟩ := hv_ex
        obtain ⟨h1, h2⟩ := hstep_mid v (3 * r + 3) (by omega) hv0 fun _ ↦ by
          rw [show 3 * r + 3 - 1 = 3 * r + 2 by omega, hu2]; omega
        exact ⟨v, hv0, h1, h2⟩
    let gFun : Fin I.n → Fin I.n := fun r ↦ Classical.choose (hchain r.val r.isLt)
    have hgSpec : ∀ r : Fin I.n,
        fv (3 * r.val) = 3 * (gFun r).val ∧
        fv (3 * r.val + 1) = 3 * (gFun r).val + 1 ∧
        fv (3 * r.val + 2) = 3 * (gFun r).val + 2 :=
      fun r ↦ Classical.choose_spec (hchain r.val r.isLt)
    have hgInj : Function.Injective gFun := fun r₁ r₂ heq ↦ by
      have h1 := (hgSpec r₁).1; have h2 := (hgSpec r₂).1; rw [heq] at h1
      exact Fin.ext (by have := hfv_inj (by omega) (by omega) (h1.trans h2.symm); omega)
    let g : Fin I.n ≃ Fin I.n :=
      Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hgInj, rfl⟩)
    refine ⟨g, ?_, ?_, fun r ↦ ?_⟩
    · have h0 := (hgSpec ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt⟩).1
      dsimp only at h0; rw [hfv0] at h0
      have hgf : g ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt⟩ =
          gFun ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt⟩ := rfl
      rw [hgf]; exact Fin.ext (by omega)
    · have hpos : 0 < I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt
      let rLast : Fin I.n := ⟨I.n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have h2 := (hgSpec rLast).2.2
      rw [show 3 * rLast.val + 2 = 3 * I.n - 1 by dsimp only [rLast]; omega, hfvlast] at h2
      have hgf : g rLast = gFun rLast := rfl
      rw [hgf]; exact Fin.ext (by omega)
    · have hr1 : r.val < I.n := Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)
      have hr2 : r.val + 1 < I.n := Nat.add_lt_of_lt_sub r.isLt
      have hr3_lt : 3 * r.val + 3 < 3 * I.n := by omega
      have hu2 := (hgSpec ⟨r.val, hr1⟩).2.2
      have hv0 := (hgSpec ⟨r.val + 1, hr2⟩).1
      have hadj : splitAdj I.n I.digraph
          ⟨3 * (g ⟨r.val, hr1⟩).val + 2, by have := (g ⟨r.val, hr1⟩).isLt; omega⟩
          ⟨3 * (g ⟨r.val + 1, hr2⟩).val, by have := (g ⟨r.val + 1, hr2⟩).isLt; omega⟩ :=
        splitAdj_congr hu2
          ((congrArg fv (by omega : (3 * r.val + 2) + 1 = 3 * (r.val + 1))).trans hv0)
          (hfv_adj (3 * r.val + 2) hr3_lt)
      have hd1 : (3 * (g ⟨r.val, hr1⟩).val + 2) / 3 = (g ⟨r.val, hr1⟩).val := by
        rw [Nat.mul_add_div (by omega)]; rfl
      have hd2 : (3 * (g ⟨r.val + 1, hr2⟩).val) / 3 = (g ⟨r.val + 1, hr2⟩).val :=
        Nat.mul_div_right _ (by omega)
      rcases hadj with ⟨_, ⟨hd, _⟩ | ⟨_, hm⟩⟩
      · exfalso; dsimp only at hd; rw [hd1, hd2] at hd
        have heq := Fin.ext_iff.mp (g.injective (Fin.ext hd)); dsimp only at heq; omega
      · dsimp only at hm
        rcases hm with ⟨_, _, hadjD⟩ | ⟨_, h0, _⟩
        · have h1 : ∀ h, (⟨(3 * (g ⟨r.val, hr1⟩).val + 2) / 3, h⟩ : Fin I.n) = g ⟨r.val, hr1⟩ :=
            fun _ ↦ Fin.ext hd1
          have h2 : ∀ h, (⟨(3 * (g ⟨r.val + 1, hr2⟩).val) / 3, h⟩ : Fin I.n) = g ⟨r.val + 1, hr2⟩ :=
            fun _ ↦ Fin.ext hd2
          rw [h1 _, h2 _] at hadjD; exact hadjD
        · omega
  · rintro ⟨g, hg0, hglast, hgadj⟩
    let splitMap : (Fin I.n ≃ Fin I.n) → Fin (3 * I.n) → Fin (3 * I.n) := fun e k ↦
      ⟨3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3, by omega⟩
    have hsplitMap_inv : ∀ (e : Fin I.n ≃ Fin I.n) (k : Fin (3 * I.n)),
        splitMap e.symm (splitMap e k) = k := fun e k ↦ by
      ext; dsimp only [splitMap]
      have hlt := (e ⟨k.val / 3, by omega⟩).isLt
      have hdiv : (3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3) / 3 =
          (e ⟨k.val / 3, by omega⟩).val := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
      have hfin : (⟨(3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3) / 3,
          by rw [hdiv]; exact hlt⟩ : Fin I.n) = e ⟨k.val / 3, by omega⟩ := Fin.ext hdiv
      rw [hfin, e.symm_apply_apply, Nat.mul_add_mod, Nat.mod_mod]
      exact Nat.div_add_mod k.val 3
    let f : Fin (3 * I.n) ≃ Fin (3 * I.n) :=
      ⟨splitMap g, splitMap g.symm, hsplitMap_inv g, hsplitMap_inv g.symm⟩
    refine ⟨f, ?_, ?_, fun k ↦ ?_⟩
    · ext; change 3 * (g ⟨0 / 3, _⟩).val + 0 % 3 = 3 * I.source.val
      have h0 : (⟨0 / 3, by omega⟩ : Fin I.n) =
          ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt⟩ := Fin.ext rfl
      rw [h0, hg0]; simp
    · ext; change 3 * (g ⟨(3 * I.n - 1) / 3, _⟩).val + (3 * I.n - 1) % 3 = 3 * I.target.val + 2
      have hpos : 0 < I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt
      have hdiv : (3 * I.n - 1) / 3 = I.n - 1 := by
        rw [show 3 * I.n - 1 = 3 * (I.n - 1) + 2 by omega, Nat.mul_add_div (by omega)]; rfl
      have hlast : (⟨(3 * I.n - 1) / 3, by rw [hdiv]; exact Nat.sub_lt hpos Nat.zero_lt_one⟩ :
          Fin I.n) = ⟨I.n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := Fin.ext hdiv
      rw [hlast, hglast]; omega
    · have hk0 : k.val < 3 * I.n := by omega
      have hk1 : k.val + 1 < 3 * I.n := by omega
      have hr1 : k.val / 3 < I.n := by omega
      let u := g ⟨k.val / 3, hr1⟩
      have hu_lt : u.val < I.n := u.isLt
      change splitAdj I.n I.digraph (splitMap g ⟨k.val, hk0⟩) (splitMap g ⟨k.val + 1, hk1⟩)
      have hval_succ : k.val % 3 < 2 →
          (splitMap g ⟨k.val + 1, hk1⟩).val = 3 * u.val + (k.val + 1) % 3 := fun h ↦ by
        dsimp only [splitMap, u]
        have hfin : (⟨(k.val + 1) / 3, by omega⟩ : Fin I.n) = ⟨k.val / 3, hr1⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      have hmod_cases : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
      rcases hmod_cases with hq | hq | hq
      · refine splitAdj_congr (x₁ := ⟨3 * u.val, by omega⟩) (y₁ := ⟨3 * u.val + 1, by omega⟩)
          (by dsimp only [splitMap, u]; rw [hq, Nat.add_zero])
          (by rw [hval_succ (by omega), show (k.val + 1) % 3 = 1 by omega])
          ⟨Fin.ext_iff.not.mpr (by dsimp only; omega),
            Or.inl ⟨by dsimp only; omega, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
      · refine splitAdj_congr (x₁ := ⟨3 * u.val + 1, by omega⟩) (y₁ := ⟨3 * u.val + 2, by omega⟩)
          (by dsimp only [splitMap, u]; rw [hq])
          (by rw [hval_succ (by omega), show (k.val + 1) % 3 = 2 by omega])
          ⟨Fin.ext_iff.not.mpr (by dsimp only; omega),
            Or.inl ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inl
              ⟨by dsimp only; omega, by dsimp only; omega⟩))⟩⟩
      · have hr2 : k.val / 3 + 1 < I.n := by omega
        let v := g ⟨k.val / 3 + 1, hr2⟩
        have hv_lt : v.val < I.n := v.isLt
        have hval_next : (splitMap g ⟨k.val + 1, hk1⟩).val = 3 * v.val := by
          dsimp only [splitMap, v]
          have hfin : (⟨(k.val + 1) / 3, by omega⟩ : Fin I.n) = ⟨k.val / 3 + 1, hr2⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, show (k.val + 1) % 3 = 0 by omega, Nat.add_zero]
        refine splitAdj_congr (x₁ := ⟨3 * u.val + 2, by omega⟩) (y₁ := ⟨3 * v.val, by omega⟩)
          (by dsimp only [splitMap, u]; rw [hq]) hval_next.symm ?_
        have hgne : u ≠ v := fun heq ↦ by
          have := Fin.ext_iff.mp (g.injective heq); dsimp only at this; omega
        have hdne : (3 * u.val + 2) / 3 ≠ (3 * v.val) / 3 := by omega
        refine ⟨Fin.ext_iff.not.mpr (by dsimp only; omega),
          Or.inr ⟨by dsimp only; exact hdne,
            Or.inl ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩⟩⟩
        have hadj := hgadj ⟨k.val / 3, by omega⟩
        have h1 : (⟨(⟨3 * u.val + 2, by omega⟩ : Fin (3 * I.n)).val / 3, by omega⟩ : Fin I.n) = u :=
          Fin.ext (by dsimp only; rw [Nat.mul_add_div (by omega)]; rfl)
        have h2 : (⟨(⟨3 * v.val, by omega⟩ : Fin (3 * I.n)).val / 3, by omega⟩ : Fin I.n) = v :=
          Fin.ext (by dsimp only; exact Nat.mul_div_right v.val (by omega))
        rw [h1, h2]; exact hadj


/-! ### Section 2: Polynomial-Time Computability and $\\mathrm{NP}$-Completeness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt [Finite αΓ] {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (ple (padd hf (pconst 1)) hg).of_eq fun x ↦
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

private lemma flatMap_finRange_eq_range_mul {N : ℕ} (R : Fin N → Fin N → Bool) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j) =
      (List.range (N * N)).map fun idx ↦
        if h : idx < N * N then
          R ⟨idx / N, Nat.div_lt_of_lt_mul h⟩
            ⟨idx % N, Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))⟩
        else false := by
  have hlen1 : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j).length =
      N * N := by simp [List.length_flatMap, List.sum_replicate]
  refine List.ext_getElem (by simp [hlen1]) fun idx h1 _ ↦ ?_
  have h1' : idx < N * N := by simpa [hlen1] using h1
  have hNpos : 0 < N := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h1')
  have hdiv : idx / N < N := Nat.div_lt_of_lt_mul h1'
  have hmod : idx % N < N := Nat.mod_lt idx hNpos
  simp only [List.getElem_map, List.getElem_range, dite_eq_left h1']
  have hget : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j)[idx]? =
      some (R ⟨idx / N, hdiv⟩ ⟨idx % N, hmod⟩) := by
    have hflat : ∀ (L : List (Fin N)) (k j : ℕ), j < N →
        (L.flatMap fun i ↦ (List.finRange N).map fun j' ↦ R i j')[k * N + j]? =
          (L[k]?).bind fun i ↦ ((List.finRange N).map fun j' ↦ R i j')[j]? := by
      intro L; induction L with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro k j hj; cases k with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero,
            Option.bind_some]
          exact List.getElem?_append_left (by simp [hj])
        | succ k' =>
          have hle : N ≤ (k' + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k')
          rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
          have hsub : (k' + 1) * N + j - ((List.finRange N).map fun j' ↦ R a j').length =
              k' * N + j := by
            rw [List.length_map, List.length_finRange, Nat.succ_mul]; omega
          rw [hsub]; exact ih k' j hj
    conv_lhs => rw [← Nat.div_add_mod idx N, Nat.mul_comm N (idx / N)]
    rw [hflat (List.finRange N) (idx / N) (idx % N) hmod]; simp [hdiv, hmod]
  rw [List.getElem?_eq_getElem (hlen1 ▸ h1'), Option.some.injEq] at hget; exact hget

private lemma computableInPolyTime_buildHamBits {α : Type} (enc : α → List Bool)
    (numV src tgt : α → ℕ) (adjFn : α × ℕ × ℕ → Bool)
    (hnum : ComputableInPolyTime enc unaryUnit numV)
    (hsrc : ComputableInPolyTime enc unaryUnit src)
    (htgt : ComputableInPolyTime enc unaryUnit tgt)
    (hadj : ComputableInPolyTime (encodeProdList enc (encodeProdList unaryUnit unaryUnit))
      encodeBool adjFn) :
    ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x ↦ oneHotBits (numV x) (src x) ++ oneHotBits (numV x) (tgt x) ++
        ((List.range (numV x * numV x)).map fun idx ↦
          adjFn (x, idx / numV x, idx % numV x))) := by
  have h1 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x ↦ oneHotBits (numV x) (src x)) :=
    (hnum.build_bool_list (peq psnd (pfst.comp hsrc))).of_eq fun _ ↦ rfl
  have h2 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x ↦ oneHotBits (numV x) (tgt x)) :=
    (hnum.build_bool_list (peq psnd (pfst.comp htgt))).of_eq fun _ ↦ rfl
  have hN1 : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun p : α × ℕ ↦ numV p.1) := pfst.comp hnum
  have h3 := (pmul hnum hnum).build_bool_list
    ((pfst.prodMk ((pdiv psnd hN1).prodMk (pmod psnd hN1))).comp hadj)
  exact papp (papp h1 h2) h3

private noncomputable def splitAdjBool (I : DirHamSTInstance) (x y : ℕ) : Bool :=
  let qx := x / 3; let rx := x % 3
  let qy := y / 3; let ry := y % 3
  let adjXY := (encodeDirHamST I).getD (2 * I.n + (qx * I.n + qy)) false
  let adjYX := (encodeDirHamST I).getD (2 * I.n + (qy * I.n + qx)) false
  (!decide (x = y)) &&
    ((decide (qx = qy) &&
      (((decide (rx = 0) && decide (ry = 1)) || (decide (rx = 1) && decide (ry = 0))) ||
       ((decide (rx = 1) && decide (ry = 2)) || (decide (rx = 2) && decide (ry = 1))))) ||
     (!decide (qx = qy) &&
      (((decide (rx = 2) && decide (ry = 0)) && adjXY) ||
       ((decide (ry = 2) && decide (rx = 0)) && adjYX))))

private lemma computableInPolyTime_splitAdjBool :
    ComputableInPolyTime (encodeProdList encodeDirHamST (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : DirHamSTInstance × ℕ × ℕ ↦ splitAdjBool q.1 q.2.1 q.2.2) := by
  let encQ := encodeProdList encodeDirHamST (encodeProdList unaryUnit unaryUnit)
  have hI : ComputableInPolyTime encQ encodeDirHamST (fun q : DirHamSTInstance × ℕ × ℕ ↦ q.1) :=
    pfst
  have hx : ComputableInPolyTime encQ unaryUnit (fun q : DirHamSTInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hy : ComputableInPolyTime encQ unaryUnit (fun q : DirHamSTInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hqx := pdiv hx (pconst 3); have hrx := pmod hx (pconst 3)
  have hqy := pdiv hy (pconst 3); have hry := pmod hy (pconst 3)
  have hadjXY := (hI.prodMk (hqx.prodMk hqy)).comp computableInPolyTime_adj_dirHamST
  have hadjYX := (hI.prodMk (hqy.prodMk hqx)).comp computableInPolyTime_adj_dirHamST
  have hsame := (peq hqx hqy).and
    ((((peq hrx (pconst 0)).and (peq hry (pconst 1))).or
      ((peq hrx (pconst 1)).and (peq hry (pconst 0)))).or
     (((peq hrx (pconst 1)).and (peq hry (pconst 2))).or
      ((peq hrx (pconst 2)).and (peq hry (pconst 1)))))
  have hdiff := (peq hqx hqy).not.and
    ((((peq hrx (pconst 2)).and (peq hry (pconst 0))).and hadjXY).or
     (((peq hry (pconst 2)).and (peq hrx (pconst 0))).and hadjYX))
  exact ((peq hx hy).not.and (hsame.or hdiff)).of_eq fun _ ↦ rfl

private lemma splitAdjBool_eq_decide (I : DirHamSTInstance) {x y : ℕ}
    (hx : x < 3 * I.n) (hy : y < 3 * I.n) :
    @decide (splitAdj I.n I.digraph ⟨x, hx⟩ ⟨y, hy⟩) (Classical.propDecidable _) =
      splitAdjBool I x y := by
  have hqx : x / 3 < I.n := Nat.div_lt_of_lt_mul hx
  have hqy : y / 3 < I.n := Nat.div_lt_of_lt_mul hy
  dsimp only [splitAdjBool]
  rw [getD_encodeDirHamST_adj I hqx hqy, getD_encodeDirHamST_adj I hqy hqx]
  apply Bool.eq_iff_iff.mpr
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  simp only [splitAdj, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff, or_assoc, and_assoc]

/-- `dirHamSTToHamST` is computable in polynomial time from `encodeDirHamST` to `encodeHamST`. -/
theorem computableInPolyTime_dirHamSTToHamST :
    ComputableInPolyTime encodeDirHamST encodeHamST dirHamSTToHamST := by
  have hnumV := pmul (pconst 3) computableInPolyTime_numVertices_dirHamST
  have hsrc := pmul (pconst 3) computableInPolyTime_source_dirHamST
  have htgt := padd (pmul (pconst 3) computableInPolyTime_target_dirHamST) (pconst 2)
  have hbuild := computableInPolyTime_buildHamBits encodeDirHamST
    (fun I ↦ 3 * I.n) (fun I ↦ 3 * I.source.val) (fun I ↦ 3 * I.target.val + 2)
    (fun q : DirHamSTInstance × ℕ × ℕ ↦ splitAdjBool q.1 q.2.1 q.2.2)
    hnumV hsrc htgt computableInPolyTime_splitAdjBool
  refine hbuild.of_encode_eq fun I ↦ ?_
  rw [encodeHamST_def]; dsimp only [dirHamSTToHamST]; congr 1
  rw [SimpleGraph.encodeFinGraph_def]; dsimp only
  rw [flatMap_finRange_eq_range_mul (N := 3 * I.n)]
  refine List.map_congr_left fun idx hidx ↦ ?_
  have hidx_lt : idx < 3 * I.n * (3 * I.n) := List.mem_range.mp hidx
  have hpos3n : 0 < 3 * I.n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx_lt)
  rw [dite_eq_left hidx_lt]
  exact splitAdjBool_eq_decide I (Nat.div_lt_of_lt_mul hidx_lt) (Nat.mod_lt idx hpos3n)

/-- Polynomial-time many-one reduction from `dirHamSTLanguage` to `hamSTLanguage`. -/
theorem polyTimeManyOneReducible_dirHamST_hamST :
    PolyTimeManyOneReducible encodeDirHamST encodeHamST dirHamSTLanguage hamSTLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨dirHamSTToHamST, computableInPolyTime_dirHamSTToHamST,
      fun I ↦ (dirHamSTToHamST_mem_iff I).symm⟩

/-- `hamSTLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeHamST`. -/
theorem hamSTLanguage_isNPHard :
    IsNPHard encodeHamST hamSTLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_dirHamST.trans polyTimeManyOneReducible_dirHamST_hamST)

/-- `hamSTLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeHamST`. -/
theorem hamSTLanguage_isNPComplete :
    IsNPComplete encodeHamST hamSTLanguage :=
  IsNPComplete.of_threeSAT_reducible hamSTLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_dirHamST.trans polyTimeManyOneReducible_dirHamST_hamST)

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Undirected $(s, t)$-Hamiltonian Path**. -/
theorem inP_hamSTLanguage_iff_eq :
    InP encodeHamST hamSTLanguage ↔
      {S : Set HamSTInstance | InP encodeHamST S} =
        {S : Set HamSTInstance | InNP encodeHamST S} :=
  hamSTLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under the 3-vertex split reduction:
`dirHamSTToHamST yesWitnessDirHamST ∈ hamSTLanguage`. -/
theorem dirHamSTToHamST_yesWitness_mem :
    dirHamSTToHamST yesWitnessDirHamST ∈ hamSTLanguage :=
  (dirHamSTToHamST_mem_iff yesWitnessDirHamST).mpr yesWitnessDirHamST_mem

/-- Concrete no-instance witness under the 3-vertex split reduction:
`dirHamSTToHamST noWitnessDirHamST ∉ hamSTLanguage`. -/
theorem dirHamSTToHamST_noWitness_not_mem :
    dirHamSTToHamST noWitnessDirHamST ∉ hamSTLanguage :=
  fun h ↦ noWitnessDirHamST_not_mem ((dirHamSTToHamST_mem_iff noWitnessDirHamST).mp h)

end Computability
