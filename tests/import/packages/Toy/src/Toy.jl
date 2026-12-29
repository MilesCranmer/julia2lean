module Toy
export stepbyone
include("step.jl")
stepbyone(x) = step(x)
end
