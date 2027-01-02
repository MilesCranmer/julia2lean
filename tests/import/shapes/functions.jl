function best(v::Vector{Int})
    b = nothing
    for x in v
        if b === nothing || x > b
            b = x
        end
    end
    return b
end

function firstpositive(v::Vector{Int})
    found = nothing
    for x in v
        if found === nothing && x > 0
            found = x
        end
    end
    return found
end

function mixed(n::Int)
    a = 0
    while n > 0
        a = n > 2 ? 0.5 : 1
        n -= 1
    end
    return a === 1
end

function twoslots(n::Int)
    a = nothing
    b = nothing
    while n > 0
        if n > 1
            a = n
        else
            b = n
        end
        n -= 1
    end
    return a === nothing || b === nothing ? 0 : a - b
end

function nested(n::Int)
    answer = nothing
    while n > 0
        k = n
        while k > 1
            if k > 3
                answer = k
            end
            k -= 1
        end
        n -= 1
    end
    return answer
end

@enum Lamp red green

function toggle(n::Int)
    lamp = red
    while n > 0
        lamp = lamp === red ? green : red
        n -= 1
    end
    return lamp === red
end

function twice_loop!(a::Vector{Int}, b::Vector{Int})
    s = 0
    for i in eachindex(a)
        a[i] += 1
        s += a[i]
    end
    for i in eachindex(b)
        b[i] += 10
        s += b[i]
    end
    return s
end

repeated!(v::Vector{Int}) = twice_loop!(v, v)

function report_last(n::Int)
    s = ""
    while n > 0
        s = string(n)
        n -= 1
    end
    return n
end
