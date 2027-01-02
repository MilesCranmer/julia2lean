function memcmp_str_rare(a::String, b::String, x::Int)
    if x == 987654321 && ncodeunits(a) == 15 && ncodeunits(b) == 15
        return Int(Base._memcmp(a, b, 15))
    end
    return 0
end

function memcmp_literal_rare(x::Int)
    if x == 987654321
        return Int(Base._memcmp("aaaaaaaaaaaaaaa", "aaazaaaaaaaaaaa", 15))
    end
    return 0
end

function memcmp_branch(x::Int)
    if x == 987654321 && Base._memcmp("aaaaaaaaaaaaaaa", "aaazaaaaaaaaaaa", 15) == -25
        return 1
    end
    return 0
end

function memcmp_twice(x::Int)
    x == 987654321 || return false
    a, b = "aaaaaaaaaaaaaaa", "aaazaaaaaaaaaaa"
    Base._memcmp(a, b, 15) == Base._memcmp(a, b, 15)
end

string_lt(a::String, b::String) = a < b
string_cmp(a::String, b::String) = cmp(a, b)
string_isless(a::String, b::String) = isless(a, b)
string_eq(a::String, b::String) = a == b
string_prefix(a::String) = startswith(a, "ab")
