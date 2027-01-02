import Functions

#print struct_padding_byte
#print struct_padding_mem
#print padding_copy
#print union_tail
#print padded_store
#print axioms struct_padding_byte.agrees
#print axioms struct_padding_mem.agrees
#print axioms padding_copy.agrees
#print axioms union_tail.agrees
#print axioms padded_store.agrees

example : struct_padding_byte 987654321 = .error .undefined := by decide +kernel
example : struct_padding_mem 987654321 = .error .undefined := by decide +kernel
example : padding_copy 987654321 = .error .undefined := by decide +kernel
example : union_tail 987654321 = .error .undefined := by decide +kernel
example : struct_padding_byte 0 = .ok 0 := by decide +kernel
example : struct_padding_mem 0 = .ok 0 := by decide +kernel
