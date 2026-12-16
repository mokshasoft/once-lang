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

module MAlonzo.Code.Once.CCC.Target.RiscV64.Emit where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Show
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg

-- Once.CCC.Target.RiscV64.Emit.showJal
d_showJal_10 ::
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Label.T_Label_28 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showJal_10 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Data.String.Base.d__'43''43'__20
              ("    jal " :: Data.Text.Text)
              (coe
                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                 (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v0))
                 (coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    (", " :: Data.Text.Text)
                    (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1)))) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12
           -> coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("    call " :: Data.Text.Text)
                (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
         _ -> coe v2)
-- Once.CCC.Target.RiscV64.Emit.showInstr
d_showInstr_18 ::
  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showInstr_18 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    ld " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         ("(" :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                            (")" :: Data.Text.Text))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sd " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         ("(" :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                            (")" :: Data.Text.Text))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_add_16 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    add " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sub " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mul_20 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    mul " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_divr_22 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    div " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_remr_24 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    rem " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sltu_26 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sltu " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slt_28 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    slt " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52
                            (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_seqz_30 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sltiu " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (", 1" :: Data.Text.Text))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_xori1_32 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    xori " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (", 1" :: Data.Text.Text))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    addi " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slli_36 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    slli " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    li " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v2))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_auipc_40 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    auipc " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla_42 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    lla " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.CCC.Label.d_thunkSym_188 (coe v2))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    lla " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) v2))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    mv " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    beq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    bne " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_blt_52 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    blt " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bge_54 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    bge " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v3))))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    bgeu " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (", 1f" :: Data.Text.Text))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58
        -> coe ("1:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd2_60 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    bgeu " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (", 2f" :: Data.Text.Text))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'2_62
        -> coe ("2:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bltu'45'fwd2_64 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    bltu " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (", 2f" :: Data.Text.Text))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beqz'45'fwd3_66 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    beqz " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (", 3f" :: Data.Text.Text))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'3_68
        -> coe ("3:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_jal_70 v1 v2
        -> coe d_showJal_10 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_jalr_72 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    jalr " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)))))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_j_74 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    j " :: Data.Text.Text)
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ret_76
        -> coe ("    ret" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call_78 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    call " :: Data.Text.Text)
             (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    call " :: Data.Text.Text) v1
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_nop_82
        -> coe ("    nop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_unimp_84
        -> coe ("    unimp" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_label_86 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
             (":" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.Emit.instrToLine
d_instrToLine_170 ::
  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_instrToLine_170 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_showInstr_18 (coe v0)) ("\n" :: Data.Text.Text)
-- Once.CCC.Target.RiscV64.Emit.programToText
d_programToText_174 ::
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_programToText_174
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v0 ->
            coe
              MAlonzo.Code.Data.String.Base.d__'43''43'__20
              (d_instrToLine_170 (coe v0))))
      (coe ("" :: Data.Text.Text))
