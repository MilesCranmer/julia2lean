function described(x::Int)
    try
        x == 3 && throw(ArgumentError("x is $x"))
        return 0
    catch e
        return length(sprint(showerror, e))
    end
end
# `string` of several types reaches Julia's tables for printing in color, with thousands of elements.
function mixed(x::Int, y::Bool)
    s = string("x=", x, ", y=", y, ", ", nothing, ", ", :ok, ", ", 'z')
    s isa String ? x : 0
end
beside_described(x::Int) = x + 1
