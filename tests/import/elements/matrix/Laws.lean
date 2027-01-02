import Functions

#print trace2
#print dimensions
#print linear
#print entry
#print accumulated

private def rectangle : JuliaMatrix Int64 := ⟨3, 2, #[1, 2, 3, 4, 5, 6], rfl⟩

theorem trace_eq (m : JuliaMatrix Int64) (hr : 1 < m.rows) (hc : 1 < m.cols) :
    trace2 m = .ok (m.getAt 1 1 + m.getAt 2 2) := by
  simp [trace2, hr, hc, show m.rows ≠ 0 by omega, show m.cols ≠ 0 by omega]

theorem trace_rectangle : trace2 rectangle = .ok 6 := by decide +kernel
theorem access_rectangle : entry rectangle 2 1 = .ok 2 ∧ entry rectangle 1 2 = .ok 4 ∧
    linear rectangle 4 = .ok 4 := by decide +kernel
theorem sum_rectangle : accumulated rectangle = some 21 := by
  change whileLoop (fun x : Int64 × Int64 => accumulated.step rectangle x.1 x.2) (1, 0) = some 21
  exact whileLoop_eq 6 rfl
theorem shape (m : JuliaMatrix Int64) : dimensions m = (m.rows.toInt64, m.cols.toInt64) := by rfl
theorem empty_shapes : trace2 ⟨0, 3, #[], rfl⟩ = .error .BoundsError ∧
    trace2 ⟨3, 0, #[], rfl⟩ = .error .BoundsError := by decide +kernel
theorem trace_false : ¬∀ m, trace2 m = .error .BoundsError := by refute
