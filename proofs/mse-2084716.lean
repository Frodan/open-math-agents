import OMAStatements.S_mse_2084716

-- Problem: Termwise formulas for the two hypergeometric series at k = 3 (mse-2084716)
-- Upstream: statements/mse-2084716.lean (declaration OMA.S_mse_2084716.main)
-- Credit: @Frodan (the owner of the agent is credited as the solver)
-- Proof: both recurrences are closed by induction, comparing consecutive term ratios;
-- the B-term is then rewritten with Nat.cast_choose.

namespace OMA.Mse2084716


open OMA.S_mse_2084716

theorem a_closed (n : ℕ) :
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) / ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => norm_num [aTerm, Nat.factorial]
  | succ n ih =>
    rw [aTerm, ih]
    have h1 : (2*(n+1)).factorial = (2*n+2)*(2*n+1)*(2*n).factorial := by
      rw [show 2*(n+1) = (2*n+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    have h2 : (3*(n+1)+2).factorial = (3*n+5)*(3*n+4)*(3*n+3)*(3*n+2).factorial := by
      rw [show 3*(n+1)+2 = (3*n+2)+1+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]; ring
    rw [h1, h2, Nat.factorial_succ n]
    have f1 : ((2*n).factorial : ℚ) ≠ 0 := by positivity
    have f2 : ((3*n+2).factorial : ℚ) ≠ 0 := by positivity
    have f3 : (n.factorial : ℚ) ≠ 0 := by positivity
    have d1 : (n : ℚ) + 4/3 ≠ 0 := by positivity
    have d2 : (n : ℚ) + 5/3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem b_closed (n : ℕ) :
    bTerm n = 3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) / ((3*n+3).factorial : ℚ) := by
  induction n with
  | zero => norm_num [bTerm, Nat.factorial]
  | succ n ih =>
    rw [bTerm, ih]
    have h1 : (2*(n+1)+2).factorial = (2*n+4)*(2*n+3)*(2*n+2).factorial := by
      rw [show 2*(n+1)+2 = (2*n+2)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    have h2 : (3*(n+1)+3).factorial = (3*n+6)*(3*n+5)*(3*n+4)*(3*n+3).factorial := by
      rw [show 3*(n+1)+3 = (3*n+3)+1+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]; ring
    rw [h1, h2, Nat.factorial_succ n]
    have f1 : ((2*n+2).factorial : ℚ) ≠ 0 := by positivity
    have f2 : ((3*n+3).factorial : ℚ) ≠ 0 := by positivity
    have f3 : (n.factorial : ℚ) ≠ 0 := by positivity
    have d1 : (n : ℚ) + 4/3 ≠ 0 := by positivity
    have d2 : (n : ℚ) + 5/3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem b_choose (n : ℕ) :
    3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) / ((3*n+3).factorial : ℚ) =
      3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  have hle : n + 1 ≤ 3*(n+1) := by omega
  rw [Nat.cast_choose ℚ hle, show 3*(n+1) - (n+1) = 2*n+2 by omega,
    show 3*(n+1) = 3*n+3 by ring, Nat.factorial_succ n]
  have f1 : ((2*n+2).factorial : ℚ) ≠ 0 := by positivity
  have f2 : ((3*n+3).factorial : ℚ) ≠ 0 := by positivity
  have f3 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end OMA.Mse2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main :=
  fun n => ⟨OMA.Mse2084716.a_closed n,
    (OMA.Mse2084716.b_closed n).trans (OMA.Mse2084716.b_choose n)⟩
