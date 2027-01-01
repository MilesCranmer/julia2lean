# One struct whose first parameter is a value: a number, a symbol, a Boolean or a tuple.
struct Point{A,B}
    t::Val{A}
    x::B
end
getx(p::Point{2,Float64}) = p.x
shift(p::Point{2,Float64}, d::Float64) = Point(p.t, p.x + d)
make(x::Int) = Point(Val(:a), x)
double(p::Point{:a,Int}) = Point(p.t, 2 * p.x)
flag(p::Point{true,Bool}) = !p.x
raise(x::Bool) = Point(Val(true), x)
nested(p::Point{(1,2),Point{2,Float64}}) = p.x.x
nest(x::Float64) = Point(Val((1, 2)), Point(Val(2), x))
