{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg

-- Once.CCC.Target.X86-32.Syntax.Mem
d_Mem_10 = ()
data T_Mem_10
  = C_base_12 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_base'43'disp_14 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
                      Integer |
    C_label'45'rel_16 Integer |
    C_abs'45'sym_18 MAlonzo.Code.Agda.Builtin.String.T_String_6 Integer
-- Once.CCC.Target.X86-32.Syntax.Operand
d_Operand_20 = ()
data T_Operand_20
  = C_reg_22 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_mem_24 T_Mem_10 | C_imm_26 Integer
-- Once.CCC.Target.X86-32.Syntax.Instr
d_Instr_28 = ()
data T_Instr_28
  = C_mov_30 T_Operand_20 T_Operand_20 |
    C_lea_32 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
             T_Mem_10 |
    C_push_34 T_Operand_20 |
    C_pop_36 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_add_38 T_Operand_20 T_Operand_20 |
    C_sub_40 T_Operand_20 T_Operand_20 |
    C_sbb_42 T_Operand_20 T_Operand_20 |
    C_imul_44 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
              T_Operand_20 |
    C_cmp_46 T_Operand_20 T_Operand_20 |
    C_test_48 T_Operand_20 T_Operand_20 | C_jmp_50 T_Operand_20 |
    C_jne_52 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_je_54 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_call_56 T_Operand_20 |
    C_call'45'sym_58 MAlonzo.Code.Agda.Builtin.String.T_String_6 |
    C_call'45'l_60 MAlonzo.Code.Once.CCC.Label.T_Label_28 | C_ret_62 |
    C_nop_64 | C_ud2_66 | C_jbe'45'fwd_68 | C_local'45'1_70 |
    C_jbe'45'fwd2_72 | C_local'45'2_74 |
    C_label_76 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_mov'45'code_78 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
                     MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_jmp'45'l_80 MAlonzo.Code.Once.CCC.Label.T_Label_28
-- Once.CCC.Target.X86-32.Syntax.Program
d_Program_82 :: ()
d_Program_82 = erased
-- Once.CCC.Target.X86-32.Syntax.slot-size
d_slot'45'size_84 :: Integer
d_slot'45'size_84 = coe (4 :: Integer)
-- Once.CCC.Target.X86-32.Syntax.slots
d_slots_86 :: Integer -> Integer
d_slots_86 v0 = coe mulInt (coe v0) (coe d_slot'45'size_84)
