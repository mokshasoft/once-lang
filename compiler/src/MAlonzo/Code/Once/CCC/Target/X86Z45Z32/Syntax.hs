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
-- Once.CCC.Target.X86-32.Syntax.Cc
d_Cc_20 = ()
data T_Cc_20
  = C_cc'45'e_22 | C_cc'45'ne_24 | C_cc'45'l_26 | C_cc'45'ge_28 |
    C_cc'45'g_30 | C_cc'45'le_32
-- Once.CCC.Target.X86-32.Syntax.Operand
d_Operand_34 = ()
data T_Operand_34
  = C_reg_36 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_mem_38 T_Mem_10 | C_imm_40 Integer
-- Once.CCC.Target.X86-32.Syntax.Instr
d_Instr_42 = ()
data T_Instr_42
  = C_mov_44 T_Operand_34 T_Operand_34 |
    C_lea_46 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
             T_Mem_10 |
    C_push_48 T_Operand_34 |
    C_pop_50 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_add_52 T_Operand_34 T_Operand_34 |
    C_sub_54 T_Operand_34 T_Operand_34 |
    C_sbb_56 T_Operand_34 T_Operand_34 |
    C_imul_58 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
              T_Operand_34 |
    C_imul3_60 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
               MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 Integer |
    C_imul1_62 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_sar_64 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
             Integer |
    C_leax_66 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 Integer
              Integer |
    C_leai_68 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 Integer |
    C_cltd_70 | C_idiv_72 T_Operand_34 |
    C_setcc_74 T_Cc_20
               MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_movzb_76 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
               MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 |
    C_cmp_78 T_Operand_34 T_Operand_34 |
    C_test_80 T_Operand_34 T_Operand_34 | C_jmp_82 T_Operand_34 |
    C_jne_84 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_jcc_86 T_Cc_20 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_je_88 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_call_90 T_Operand_34 |
    C_call'45'sym_92 MAlonzo.Code.Agda.Builtin.String.T_String_6 |
    C_call'45'l_94 MAlonzo.Code.Once.CCC.Label.T_Label_28 | C_ret_96 |
    C_nop_98 | C_ud2_100 | C_jbe'45'fwd_102 | C_local'45'1_104 |
    C_jbe'45'fwd2_106 | C_jb'45'fwd2_108 | C_je'45'fwd3_110 |
    C_local'45'3_112 | C_local'45'2_114 |
    C_label_116 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_mov'45'code_118 MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
                      MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_jmp'45'l_120 MAlonzo.Code.Once.CCC.Label.T_Label_28
-- Once.CCC.Target.X86-32.Syntax.Program
d_Program_122 :: ()
d_Program_122 = erased
-- Once.CCC.Target.X86-32.Syntax.slot-size
d_slot'45'size_124 :: Integer
d_slot'45'size_124 = coe (4 :: Integer)
-- Once.CCC.Target.X86-32.Syntax.slots
d_slots_126 :: Integer -> Integer
d_slots_126 v0 = coe mulInt (coe v0) (coe d_slot'45'size_124)
