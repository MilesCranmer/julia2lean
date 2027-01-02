byte_at(s::String, i::Int) = codeunit(s, i)
head_char(s::String) = s[1]
begins_ab(s::String) = startswith(s, "ab")
begins(s::String, prefix::String) = startswith(s, prefix)
char_count(s::String) = length(s)
count_a(s::String) = count(c -> c == 'a', s)
function count_chars(s::String)
    n = 0
    for c in s
        n += 1
    end
    n
end
has_x(s::String) = 'x' in s
greet(name::String) = "hello $name"
concat_text(s::String, t::String) = s * t
slice_text(s::String) = s[2:3]
upper_text(s::String) = uppercase(s)
reverse_text(s::String) = reverse(s)
join_text(v::Vector{String}) = join(v, ",")
ends_ab(s::String) = endswith(s, "ab")
string_text(s::String, t::String) = string(s, t)
