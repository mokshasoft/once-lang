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

module MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg

-- Once.CCC.Target.RiscV64.Syntax.Instr
d_Instr_10 = ()
data T_Instr_10
  = C_ld_12 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
            MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 Integer |
    C_sd_14 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
            MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 Integer |
    C_add_16 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_sub_18 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_mul_20 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_divr_22 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_remr_24 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_sltu_26 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_addi_28 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 Integer |
    C_li_30 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 Integer |
    C_auipc_32 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
               Integer |
    C_lla_34 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_lla'45'sym_36 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
                    MAlonzo.Code.Agda.Builtin.String.T_String_6 |
    C_mv_38 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
            MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_beq_40 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_bne_42 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_blt_44 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_bge_46 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_bgeu'45'fwd_48 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
                     MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_local'45'1_50 |
    C_bgeu'45'fwd2_52 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
                      MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 |
    C_local'45'2_54 |
    C_jal_56 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
             MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_jalr_58 MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 Integer |
    C_j_60 MAlonzo.Code.Once.CCC.Label.T_Label_28 | C_ret_62 |
    C_call_64 Integer |
    C_call'45'sym_66 MAlonzo.Code.Agda.Builtin.String.T_String_6 |
    C_nop_68 | C_unimp_70 |
    C_label_72 MAlonzo.Code.Once.CCC.Label.T_Label_28
-- Once.CCC.Target.RiscV64.Syntax.Program
d_Program_74 :: ()
d_Program_74 = erased
-- Once.CCC.Target.RiscV64.Syntax.Function
d_Function_76 = ()
data T_Function_76 = C_mkfun_86 Integer [T_Instr_10]
-- Once.CCC.Target.RiscV64.Syntax.Function.name
d_name_82 :: T_Function_76 -> Integer
d_name_82 v0
  = case coe v0 of
      C_mkfun_86 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.Syntax.Function.body
d_body_84 :: T_Function_76 -> [T_Instr_10]
d_body_84 v0
  = case coe v0 of
      C_mkfun_86 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.Syntax.slot-size
d_slot'45'size_88 :: Integer
d_slot'45'size_88 = coe (8 :: Integer)
-- Once.CCC.Target.RiscV64.Syntax.slots
d_slots_90 :: Integer -> Integer
d_slots_90 v0 = coe mulInt (coe v0) (coe d_slot'45'size_88)
-- Once.CCC.Target.RiscV64.Syntax.instr-consumed-slots
d_instr'45'consumed'45'slots_94 :: T_Instr_10 -> Integer
d_instr'45'consumed'45'slots_94 v0
  = coe seq (coe v0) (coe (0 :: Integer))
-- Once.CCC.Target.RiscV64.Syntax.program-consumed-slots
d_program'45'consumed'45'slots_96 :: [T_Instr_10] -> Integer
d_program'45'consumed'45'slots_96 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216 (coe addInt)
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_instr'45'consumed'45'slots_94) (coe v0))
